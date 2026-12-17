"""Independent 4^3 plus box check by slicing along the third coordinate.
Retain the joint law on the middle 2^3. There are 2^64 spin configurations.
Each in-plane wire, each vertical wire and every exterior bond are counted once.
No list of clusters or probabilities from the proof is used.
"""
from fractions import Fraction
from itertools import product
from math import comb

L = 4
P = 1 << (L*L)
W = 67           # total count <= 2^64, no carry
D = 12           # v=e^(-2 K), x=v^2
MOD = 1 << (W*(D+1))
MASK = (1 << W)-1
inner = (5, 6, 9, 10)


def plus_line(line):
    # spin zero is plus
    row = [0] + line + [0]
    return sum(x != y for x, y in zip(row, row[1:]))


def intra(s):
    a = [(s >> j) & 1 for j in range(16)]
    return sum(plus_line(a[4*j:4*j+4]) + plus_line(a[j::4]) for j in range(4))


def pack(s):
    return sum(((s >> b) & 1) << i for i, b in enumerate(inner))


dist = [s.bit_count() for s in range(P)]
inplane = [intra(s) for s in range(P)]
label = [pack(s) for s in range(P)]


def truncated_joint():
    # Left and right each have one outside face, absorbed here.
    # Kronecker matrix product with [[1,v],[v,1]], truncated after each wire.
    a = [1 << (W*(c+d)) if c+d<=D else 0 for c,d in zip(inplane,dist)]
    for bit in range(16):
        z = 1 << bit
        for offset in range(0,P,z+z):
            for s in range(offset,offset+z):
                t = s+z
                u,w = a[s],a[t]
                a[s],a[t] = (u+(w<<W))%MOD, (w+(u<<W))%MOD
    left = {}
    for s,c in enumerate(inplane):
        if c <= D:
            u = (a[s] << (c*W)) % MOD
            if u:
                left[s] = u
    joint = [0]*256
    for s,u in left.items():
        for t,w in left.items():
            i = label[s]+16*label[t]
            joint[i] = (joint[i] + ((u*w) << (W*dist[s^t]))) % MOD
    print("v^0..v^12, surviving middle-plane states",len(left))
    assert all(u >> (i*W) & MASK == 0 for u in joint for i in range(1,D+1,2))
    return [[(u>>(2*i*W)) & MASK for i in range(7)] for u in joint]


def finite_joint():
    # At v=1/2 retain ALL configurations. Each of 240 bonds has weight 2 or 1.
    # This second contraction uses full integers, without coefficient packing.
    def wires(a):
        for bit in range(16):
            z = 1 << bit
            for offset in range(0,P,z+z):
                for s in range(offset,offset+z):
                    t = s+z
                    u,w = a[s],a[t]
                    a[s],a[t] = u+u+w,u+w+w
        return a
    a = wires([1<<(56-c-d) for c,d in zip(inplane,dist)])
    half = [u<<(40-c) for u,c in zip(a,inplane)]
    joint = [0]*256
    for tag in range(16):
        part = wires([u if i==tag else 0 for i,u in zip(label,half)])
        for t,w in enumerate(part):
            joint[tag*16+label[t]] += w*half[t]
    assert 2**240 <= sum(joint) <= 2**304
    assert all(w>0 for w in joint)
    return joint


def sign(a,b):
    return 1-2*((a&b).bit_count() % 2)


def cut(a):
    # Coordinates on the actual cube, direct comparison with all six neighbours
    T = {p for b,p in enumerate(product(range(2), repeat=3)) if (a>>b)&1}
    return sum(tuple(v+e*(j==i) for j,v in enumerate(p)) not in T
               for p in T for i in range(3) for e in (1,-1))


def main():
    raw = truncated_joint()
    z = list(map(sum,zip(*raw)))
    assert z[0] == 1 and z[3] == 64 and z[5] == 144
    print("partition x^0..6",z)
    actual = finite_joint()
    den = sum(actual)
    print("v=1/2, all configurations, 2^240 times partition",den)
    signatures = {}
    x = Fraction(1,4)
    t = (1-x**3)/(1+x**3)
    first = set()
    for a in range(256):
        k = a.bit_count()
        d = cut(a)
        g = [sum(sign(a,b)*raw[b][i] for b in range(256)) for i in range(7)]
        # G*(1+x^3)^k - (1-x^3)^k*(1-2*d*x^5), in the common denominator.
        r = []
        for i in range(7):
            b = 0
            for j in range(1+i//3):
                b += comb(k,j) * (g[i-3*j] - (-1)**j*z[i-3*j])
                if i >= 5+3*j:
                    b += 2*d*comb(k,j)*(-1)**j*z[i-5-3*j]
            r.append(b)
        assert r[:6] == [0]*6
        signatures.setdefault((k,d),set()).add(r[6])
        N = sum(sign(a,b)*w for b,w in enumerate(actual))
        G = Fraction(N,den)
        assert 0 <= G <= t**((k+1)//2)
        if 24 not in first and k==4 and d==24:
            print("k=4 checkerboard G, exact",G)
            first.add(24)
        if k==4 and d==16 and 16 not in first:
            print("k=4 square G, exact",G)
            first.add(16)
        # Direct joint distribution and all-positive event inversion
        # using marginalisation, independent of the Fourier signs.
        v = sum((-2)**y.bit_count()*sum(w for b,w in enumerate(actual) if b&y==y)
                for y in range(256) if y&a==y)
        assert N==v
        if a:
            assert k*Fraction(actual[a],den)<=1
    print("mask count",len(raw),"distinct (k,cut)",len(signatures))
    print("k,cut : observed residual coefficient x^6",sorted((k,d,sorted(v))
          for (k,d),v in signatures.items()))
    assert len({tuple((w for w in values)) for values in signatures.values()})>1
    print("all low-coefficient, sign, atom and independent-set checks passed")


if __name__ == "__main__":
    main()
