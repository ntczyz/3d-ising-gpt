"""Cross-check finite-window transfer by exact word averaging and marked matrices."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import numpy as np
from Bridge153Check import transfer, eliminate, triangle
from Bridge153SlopeCheck import doubled


def enumerate_words(n, sequence, R):
    old = {a: [(b,) for b in range(1 << n)] for a in range(1 << n)}
    for i in sequence:
        new = {x: [] for x in old if not (x >> i & 1)}
        for start, outputs in new.items():
            stack = [(start, (), 0)]
            while stack:
                state, prefix, age = stack.pop()
                for path in old[state]:
                    joined = prefix + path
                    if path[-1] in new:
                        outputs.append(joined)
                    elif age + 1 < R:
                        stack.append((path[-1], joined, age+1))
        old = new
    assert set(old) == {0} and len(set(old[0])) == len(old[0])
    return old[0]


def spin(x, mask):
    return (-1)**((x & mask).bit_count() % 2)


def word_law(M, z, paths, mask):
    result = defaultdict(F)
    for p in paths:
        weight = F(1)
        for i, j in zip((0,)+p, p):
            weight *= z * M[i, j]
        result[tuple(x & mask for x in p)] += weight
    return result


def future_law(law, n):
    # Enumerate future words independently of the register representation.
    mass = sum(law.values())
    caps = {}
    for r in range(1, n+1):
        caps[r] = defaultdict(F)
        for p, v in law.items():
            caps[r][p[:r]] += v
    prefixes = {(): F(1)}
    for _ in range(n):
        new = defaultdict(F)
        for p, a in prefixes.items():
            if len(p) == n:
                new[p] += a * mass
            else:
                for q, b in caps[n-len(p)].items():
                    new[(p+q)[:n]] += a*b
        prefixes = new
    return prefixes


def observed(p, masks):
    val = 1
    for x, mask in zip(p, masks):
        val *= spin(x, mask)
    return val


def direct(law, masks):
    n = len(masks)-1
    prefixes = future_law(law, n)
    tails = [sum(v * observed(q, masks[j:]) for q, v in prefixes.items())
             for j in range(1, n+2)]
    total = F(0)
    for p, v in law.items():
        for start in range(len(p)):
            a = p[start:start+n+1]
            total += v * observed(a, masks) * tails[len(a)-1]
    return total


def marks(T, masks):
    # Waiting, then forward count 1..b. State b is terminal.
    b, N = len(masks), len(T)
    K = np.zeros(((b+1)*N, (b+1)*N), dtype=T.dtype)
    K[:N,:N] = K[-N:,-N:] = T
    for i, mask in enumerate(masks):
        K[i*N:(i+1)*N, (i+1)*N:(i+2)*N] = T * [spin(x, mask) for x in range(N)]
    return K


def register(T, t, m, z, w, R, masks):
    b = len(masks)
    A = eliminate(triangle(z * marks(T, masks), t, m, R), w, R)
    assert A.shape == (b+1, b+1)
    v = A[0].copy()
    v[0] = 0
    for _ in range(b-1):
        v = v @ A
    return v[b], A[0,0]


def check(m, n, R, r, z, mask_sets):
    q = r*r
    t = (q*q - 1)/(q*q + 1)
    G = [(i, i+1) for i in range(n-1)]
    M = transfer(m+n, G, r, t)
    T = transfer(n, G, r, t)
    w = list(reversed(range(n)))
    words = enumerate_words(n+m, list(range(n,n+m))+w, R)
    law = word_law(M, z, words, (1 << n)-1)
    mass, length = doubled(T, np.ones_like(T), z, m, w, R, t)
    assert mass == sum(law.values())
    assert length == sum(len(p)*a for p, a in law.items())
    normal = {p: v / mass for p, v in law.items()}
    results = []
    for masks in mask_sets:
        val = direct(law, masks)
        marked, scalar = register(T, t, m, z, w, R, masks)
        assert val == marked and scalar == mass
        assert abs(val) <= length * mass ** (len(masks)-1)
        if not any(masks):
            assert val == length * mass ** (len(masks)-1)
        # A one-layer shift of every mask preserves the normalized answer.
        shift = direct(normal, [0] + masks)
        assert shift == val / mass**len(masks)
        results.append(dict(masks=masks, normalized_exact=str(val / (length*mass**(len(masks)-1)))))
    return dict(m=m, n=n, R=R, q=str(q), t=str(t), z=str(z), words=len(words), tests=results)


def tilt_test():
    t, z = F(1,5), F(5,4)
    B, M = transfer(1, [], F(1), t), transfer(2, [], F(1), t)
    assert eliminate(z*B, [0], 2)[0,0] == 1
    words = enumerate_words(2, [1,0], 2)
    ans = []
    for s in (F(-1,2), F(1,2)):
        for future in product(range(4), repeat=2):
            top = F(0)
            for p in words:
                weight = F(1)
                for k, (i,j) in enumerate(zip((0,)+p,p)):
                    v1, v2 = (p[k+1:] + future)[:2]
                    g = spin(v1, 3) * spin(v2, 1) * (spin(i, 1) - t * spin(j, 1))/2
                    weight *= z * M[i,j]*(1+s*g)
                top += weight
            assert 0 < top <= 1
            ans.append(top)
    return dict(t=str(t), aux_root=str(z), cases=len(ans), maximum=str(max(ans)), minimum=str(min(ans)))


def main():
    one = [[1], [1,1], [0,0,0], [1,0,1], [1,1,0,1], [1,0,0,0,1], [1,0,0,0,0,0,1]]
    two = [[3], [1,2], [2,1,3], [0,0,0,0], [3,0,2,1], [1,0,0,2,0,3]]
    r, z = F(4,3), F(3,5)
    cases = [check(m,n,R,r,z,masks) for m,n,R,masks in
             [(1,1,2,one),(1,1,3,one),(2,1,2,one),(0,2,2,two),(1,2,2,two)]]
    output = dict(arithmetic="fractions.Fraction", cases=cases, adaptive=tilt_test(),
                  marks=sum(len(c["tests"]) for c in cases))
    Path(__file__).with_suffix(".json").write_text(json.dumps(output, indent=2)+"\n", encoding="utf8")
    print(output["marks"], output["adaptive"])


if __name__ == "__main__":
    main()
