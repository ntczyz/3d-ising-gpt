from collections import defaultdict
from itertools import product
from sympy import Matrix,Poly,symbols,factor_list,primerange
from functools import cache
x=symbols('x')
def counts(mask):
    return [(mask>>(2+2*i)&3).bit_count() for i in range(3)]
def key(mask):
    a,b=mask&1,mask>>1&1
    u,v,w=counts(mask)
    return min((a,b,u,v,w),(b,a,w,v,u))
def cut(mask):
    a,b=mask&1,mask>>1&1
    u,v,w=counts(mask)
    return 2*mask.bit_count()-a*(u+v)-b*(v+w)
@cache
def data():
    orbits=defaultdict(list)
    for m in range(256):orbits[key(m)].append(m)
    groups=list(orbits.values())
    M=Matrix([[sum(2**(32-2*cut(row[0])-(row[0]^s).bit_count()) for s in col) for col in groups] for row in groups])
    C=2**64*3**8//2**40 # (1-q²)^8 h^12 = 3^8 /2^40
    return M,C
if __name__=='__main__':
    M,C=data()
    print('dimension',M.rows,'C',C,flush=True)
    f=M.charpoly(x).as_poly()
    print('factoring',flush=True)
    for g,e in f.factor_list()[1]:
        print('factor',g.degree(),e, g.as_expr() if g.degree()<3 else '',flush=True)

def sieve():
    M,C=data(); p=M.charpoly(x).as_poly()
    mid=331776
    g=p.exquo(Poly((x-mid)**3,x))
    allowed=set(range(61)); witnesses=[]
    for prime in primerange(5,1000):
        f=g.set_modulus(prime)
        if f.gcd(f.diff()).degree()>0:continue
        fs=f.factor_list()[1]
        deg=[u.degree() for u,e in fs]
        poss={0}
        for k in deg:poss|={i+k for i in poss}
        if allowed-poss:
            allowed &=poss
            print(prime,deg,sorted(allowed),flush=True)
            witnesses.append((prime,fs))
        if len(allowed)==2:break
    assert allowed=={0,60}
    return witnesses
if __name__=='__main__':sieve()

def paired():
    M,C=data()
    rem=M.charpoly(x).as_poly().exquo(Poly((x-331776)**3,x))
    orig=rem
    g=Poly(0,x)
    for k in range(30,-1,-1):
        v=rem.nth(30+k)
        g+=Poly(v*x**k,x)
        rem-=Poly(v*x**(30-k)*(x*x+C)**k,x)
    assert rem.is_zero
    for p in primerange(5,1300):
        z=g.set_modulus(p)
        if z.gcd(z.diff()).degree():continue
        ds=[v.degree() for v,k in z.factor_list()[1]]
        # powers giving a single transposition or a single 3-cycle
        if ds==[1,29] or (ds.count(2)==1 and sum(d%2==0 for d in ds)==1) or (ds.count(3)==1 and sum(d%3==0 for d in ds)==1):
            print('pair degrees',p,ds,flush=True)
            if ds.count(2)==1 and sum(d%2==0 for d in ds)==1:break
    return g
if __name__=='__main__':paired()

def pf_interval():
    from fractions import Fraction as Q
    M,_=data();u=Matrix.ones(M.rows,1)
    for k in range(24):
        w=M*u
        ratios=[Q(int(b),2**32*int(a)) for a,b in zip(u,w)]
        u=w
    lo,hi=min(ratios),max(ratios)
    assert Q(1)<lo<=hi
    print('certified bracket outside midpoint:',(lo*10**12).__floor__(),(hi*10**12).__ceil__(),'over 10^12')
if __name__=='__main__':pf_interval()

