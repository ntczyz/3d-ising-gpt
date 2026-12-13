"""Independent integer enumeration of the first correction and its interior cancellations.
Run from any working directory. No imports from previous rounds.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product
import json
from math import comb
from pathlib import Path

M = 10
origin = (0, 0, 0)
root = Path(__file__).resolve().parent


@lru_cache(None)
def neighbors(x, direction):
    result = []
    for d in range(3):
        for t in (-1, 1):
            y = x[:d] + (x[d]+t,) + x[d+1:]
            if y < origin and abs(y[d])-abs(x[d]) == direction:
                result.append(y)
    return tuple(result)


def up(x):
    return neighbors(x, 1)


def gap(x,y):
    return sum(abs(a-b) for a,b in zip(x,y))


def good(x):
    return all(abs(a) >= 2 for a in x)


@lru_cache(None)
def end(x,y,n):
    """Count strictly outward ordered continuations that first meet n layers later."""
    if x == y:
        return int(n == 0)
    if n <= 0 or gap(x,y) > 2*n or any(a*b < 0 for a,b in zip(x,y)):
        return 0
    if x > y:
        return end(y,x,n)
    return sum(end(s,t,n-1) for s,t in product(up(x),up(y)))


def octant():
    a = [sum(comb(n,k)**2*comb(2*k,k) for k in range(n+1)) for n in range(M+2)]
    f = [0]
    for n in range(1,M+2):
        f.append(a[n] - sum(f[i]*a[n-i] for i in range(1,n)))
    return f


def enumerate_counts():
    # Each prefix is ordered and has no meeting past the origin.
    # One defect can add two edges, so M+1 gives a safe reachability filter.
    plain, P, S, T, J = (defaultdict(int) for _ in range(5))
    prefix = {(origin,origin): 1}
    for j in range(1,M+2):
        after = defaultdict(int)
        for (x,y),w in prefix.items():
            g = good(x) and good(y)
            if g and j <= M:
                for n in range(j,M+2):
                    P[n,j] += w*end(x,y,n-j+1)
            for p,s in product(up(x),up(y)):
                if p == s:
                    plain[j] += w
                    continue
                if j <= M and gap(p,s) <= 2*(M+1-j):
                    after[p,s] += w
                if j == 1 or j > M:
                    continue
                # The chord is x--s. This labels the arms by the chord itself.
                if s in up(x):
                    for m in range(j+1,M+1):
                        J[m,j,g] += w*end(p,s,m-j)
                # x--p--z--r is the longer arm. Require disjoint local vertices.
                for z in neighbors(p,-1):
                    if z in (x,y):
                        continue
                    for r in up(z):
                        if r == p:
                            continue
                        if r == s:
                            T[j,g] += w
                        else:
                            for m in range(j+1,M+1):
                                S[m,j,g] += w*end(r,s,m-j)
        prefix = after
    return plain,P,S,T,J


def main():
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    plain,P,S,T,J = enumerate_counts()
    f = octant()
    rows = []
    for m in range(2,M+1):
        cuts = []
        for j in range(1,m+1):
            pm, pn = P[m,j], P[m+1,j]
            part = dict(j=j,P_m=pm,P_next=pn,P_diag=P[j,j])
            if j < m:
                sg, jg = S[m,j,True], J[m,j,True]
                assert sg == pn-5*pm, (m,j,sg,pn-5*pm)
                assert 3*jg == P[j,j]*f[m-j+1], (m,j,jg,P[j,j],f[m-j+1])
                part.update(S_good=sg,S_expected=pn-5*pm,
                            J_good=jg,three_J_expected=P[j,j]*f[m-j+1])
            else:
                twice = T[m,True]
                assert twice%2 == 0 and twice == pn-4*pm, (m,j,twice,pn-4*pm)
                part.update(T_good=twice//2,twice_T_expected=pn-4*pm)
            cuts.append(part)
        s = sum(S[m,j,g] for j in range(1,m) for g in (False,True))
        t = T[m,False]+T[m,True]
        h = sum(J[m,j,g] for j in range(1,m) for g in (False,True))
        assert plain[m]%2 == t%2 == 0
        rows.append(dict(m=m,N=plain[m]//2,S=s,T=t//2,J=h,A=s+t//2-h,cuts=cuts))
    for key in ("S_good","T_good","J_good"):
        assert any(c.get(key,0) for r in rows for c in r["cuts"])
    old = root/"Return181.json"
    if old.exists():
        for ref in json.loads(old.read_text(encoding="utf-8")):
            if 2 <= ref["m"] <= M:
                r = rows[ref["m"]-2]
                assert (r["N"],r["S"],r["T"],r["J"],r["A"]) == (
                    ref["N"],ref["one_peak"],ref["two_peaks"],ref["chords"],ref["B"]-ref["next_N"])
        print("Historical overlap checked")
    obj = dict(max_m=M,good="Each coordinate of each endpoint at layer j-1 has |value| >= 2",
               f_ordered_octant=f,rows=rows)
    (root/"Bulk184.json").write_text(json.dumps(obj,indent=2)+"\n",encoding="utf-8")
    print(rows[-1])


if __name__=="__main__":
    main()
