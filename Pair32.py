"""Pair-sum polynomials from the physical 2 by W strip at q=1/2."""
from collections import Counter
from math import comb
import sympy as sy
from Width31 import perm

def reps_orbits(w):
    states=range(4**w)
    def canon(x):
        return min(perm(x,w,s,r)^i for s in (0,1) for r in (0,1) for i in (0,4**w-1))
    orbit={}
    for x in states: orbit.setdefault(canon(x),[]).append(x)
    return orbit

def exponent(x,y,w):
    h=sum(((x>>(2*i))^(x>>(2*i+1)))&1 for i in range(w))
    h+=((x^(x>>2))&((1<<(2*w-2))-1)).bit_count()
    return h+(x^y).bit_count()

def orbit_matrix(w):
    O=reps_orbits(w)
    return sy.Matrix([[sum(2**(5*w-2-exponent(x,y,w)) for x in cls) for cls in O.values()] for y in O])

def paired(w):
    M=orbit_matrix(w); cp=M.charpoly().as_poly(); z=cp.gens[0]
    C=2**(3*w-2)*3**(2*w)
    if w==4: cp=cp.exquo(sy.Poly((z-sy.isqrt(C))**4,z)) if hasattr(sy,'isqrt') else cp.exquo(sy.Poly((z-2592)**4,z))
    d=cp.degree()//2
    P=0
    for k in reversed(range(d+1)):
        a=cp.nth(d+k); P+=a*z**k
        cp=cp-sy.Poly(a*z**(d-k)*(z*z+C)**k,z)
    assert cp.is_zero
    return sy.Poly(P,z)
if __name__=='__main__':
    for w in [3,4]:
        P=paired(w)
        print('width',w,'degree',P.degree(),'coefficients:',P.all_coeffs(),flush=True)
        for p in sy.primerange(5,5000):
            if sy.Poly(P,modulus=p).is_irreducible:
                print('irreducible prime',p,flush=True)
                break
def strip_traces(n, widths=(3,4), prime=101):
    """Tr_H(T^n) by column extension, including reflected time closure."""
    import numpy as np
    D=4**n; q=(prime+1)//2
    powers=np.array([pow(q,i,prime) for i in range(8*n+1)])
    a=np.arange(D)
    col=[[int(x)>>(2*t)&3 for t in range(n)] for x in a]
    distance=lambda x,y:(x^y).bit_count()
    bitcounts=np.array([x.bit_count() for x in range(D)])
    G=powers[bitcounts[a[:,None]^a[None,:]]]
    e=np.array([sum(v in (1,2) for v in row)+sum(distance(x,y) for x,y in zip(row,row[1:])) for row in col])
    last=np.array([r[-1] for r in col]); first=np.array([r[0] for r in col])
    out={w:0 for w in widths}
    for flip in (0,3):
        for swap in (False,True):
            phi=(((first&1)<<1)+(first>>1) if swap else first)^flip
            close=bitcounts[last[:,None]^phi[None,:]]
            d=powers[e+close.diagonal()]
            double=powers[e[:,None]+e[None,:]+close+close.T]
            for w in widths:
                v=d
                for _ in range(w-1): v=(d*(G@v%prime))%prime
                ordinary=int(v.sum())%prime
                z=double
                for _ in range(w//2-1): z=double*((G@z%prime)@G.T%prime)%prime
                if w%2==0: twisted=int((z*G).sum())%prime
                elif w==1: twisted=int(d.sum())%prime
                else: twisted=int((d*((G.T@z%prime)@G%prime).diagonal()).sum())%prime
                out[w]+=ordinary+twisted
    return {w:(s*pow(8,-1,prime))%prime for w,s in out.items()}

def check_strip():
    import numpy as np
    p=101
    mats={w:np.array(orbit_matrix(w)%p,dtype=np.int64)*pow(pow(2,5*w-2,p),-1,p)%p for w in (3,4)}
    for n in (1,2,3,4):
        truths={w:int(np.trace(np.linalg.matrix_power(m,n)))%p for w,m in mats.items()}
        got=strip_traces(n,prime=p)
        assert got==truths
        print('longitudinal period',n,'folded width traces modulo',p,got)
if __name__=='__main__':
    check_strip()
