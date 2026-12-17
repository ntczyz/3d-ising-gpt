"""Exact small finite-volume witnesses for the 217-link lower bound.
Only nonnegative counts are packed. All inequalities use integers or fractions.
Run with --save once to preserve the coefficient lists, otherwise compare them.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import sys


def contract(L, plus):
    # With a plus exterior we mark a centre spin. In the free cube mark a
    # middle vertical bond. Count configurations in which the marked object
    # is negative. Each negative bond contributes v = exp(-2K).
    W = L**3+2
    count = 1 << L**2
    bonds = 3*L*L*(L-1)+(6*L*L if plus else 0)
    occ = [s.bit_count() for s in range(count)]
    target = (L-1)//2
    bit = target*(L+1)
    def face(s):
        m = 0
        for i in range(L):
            for j in range(L):
                k = i*L+j
                t = s>>k & 1
                if i:
                    m += t ^ (s>>(k-L) & 1)
                if j:
                    m += t ^ (s>>(k-1) & 1)
                if plus:
                    m += t*((i==0)+(j==0)+(i==L-1)+(j==L-1))
        return m
    P = list(map(face,range(count)))
    def wire(z, j, mark=False):
        r = 1<<j
        for a in range(0,count,r+r):
            for s in range(a,a+r):
                t = s+r
                u,v = z[s],z[t]
                if mark:
                    z[s],z[t] = v<<W,u<<W
                else:
                    z[s],z[t] = u+(v<<W),v+(u<<W)
    def calc(negative):
        z = [1<<(W*(c+int(plus)*d)) for c,d in zip(P,occ)]
        for layer in range(1,L):
            for j in range(L*L):
                wire(z,j,negative and not plus and j==bit and layer==target+1)
            if plus and negative and layer==target:
                for s in range(count):
                    if not (s>>bit)&1:
                        z[s] = 0
            for s in range(count):
                z[s] <<= W*(P[s]+(occ[s] if plus and layer==L-1 else 0))
        n = sum(z)
        assert n>>(W*(bonds+1)) == 0
        return [(n>>(W*i)) & ((1<<W)-1) for i in range(bonds+1)]
    Z,D = calc(False),calc(True)
    assert sum(Z)==2**(L**3) and sum(D)==2**(L**3-1)
    assert Z[0]==(1 if plus else 2) and D[0]==0
    assert all(a>=b for a,b in zip(Z,D))
    if plus:
        assert sum(Z[1::2])==0
    else:
        # Bipartite sublattice flip inverts every bond and the marked one.
        assert Z == Z[::-1] and all(a==b+c for a,b,c in zip(Z,D,D[::-1]))
    data = dict(L=L,plus=plus,bonds=bonds,Z=Z,D=D)
    payload = (json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()
    path = Path(__file__).with_name(('Plus' if plus else 'Free')+str(L)+'-217.json')
    if '--save' in sys.argv:
        with path.open('xb') as f:
            f.write(payload)
    else:
        assert path.read_bytes()==payload
    print(path.name,bonds,sha256(payload).hexdigest())
    return data


def value(data,v):
    a,b = v.numerator,v.denominator
    def evaluate(coeff):
        n = 0
        w = 1
        for c in reversed(coeff):
            n = n*a + c*w
            w *= b
        return n
    return 1-Q(2*evaluate(data['D']),evaluate(data['Z']))


def lower(c,S):
    # Return floor(S*sqrt(max(0,1-sqrt(24*(1-c))))) exactly.
    a,b = 0,S+1
    while b-a>1:
        j = (a+b)//2
        if (S*S-j*j)**2*c.denominator >= 24*S**4*(c.denominator-c.numerator):
            a = j
        else:
            b = j
    return a


def report():
    F,P = contract(4,False),contract(3,True)
    S = 10**9
    def endpoints(v):
        g,U = value(F,v),value(P,v)
        j = lower(g,S)
        assert 0<=g<=1 and 0<=U<=1
        lo = Q(j,S)
        assert lo==0 or (1-lo**2)**2>=24*(1-g)
        assert lo<=U
        return g,lo,U
    print("v = exp(-2K)      g4 floor / 1e9      m lower / 1e9      m upper / 1e9")
    for v in [Q(0),Q(1,32),Q(1,16),Q(1,8),Q(1,4),Q(1,3),Q(3,8),Q(2,5),Q(1,2),
              Q(3,5),Q(16,25),Q(2,3),Q(3,4),Q(7,8),Q(1)]:
        g,l,u=endpoints(v)
        print(f"{str(v):>6s} {int(S*g):>22d} {int(S*l):>19d} {-(-S*u//1):>19d}")
    n = 256
    table = [endpoints(Q(i,n)) for i in range(n+1)]
    assert all(all(a>=b for a,b in zip(row,col)) for row,col in zip(table,table[1:]))
    sq,i=max((r[2]**2-s[1]**2,i) for i,(r,s) in enumerate(zip(table,table[1:])))
    width,j=max((r[2]-s[1],j) for j,(r,s) in enumerate(zip(table,table[1:])))
    assert sq < 1 and width < 1
    print('SQUARED GAP upward /1e9',-(-S*sq//1),'cell',i,'of',n)
    print('DIRECT GAP upward /1e9',-(-S*width//1),'cell',j,'of',n)
    print('Grid is a one-sided quick bound, not the enlarging-box algorithm.')


if __name__=='__main__':
    report()
