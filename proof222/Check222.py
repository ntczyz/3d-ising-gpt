"""Each chain computed with unnormalised positive integer Boltzmann weights.
Real interval endpoints are evaluated separately using Decimal.
"""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from decimal import Decimal as D, getcontext
from collections import Counter
getcontext().prec=86
v=Q(7,11)
t=Q(2,9)

def L(x):
    return (x+v)/(1+x*v)

def chain(z,inv=False):
    # k counts pinned positives. The terminal has 2 plus, 3 minus.
    s=[(2,5)]+[(k,4) for k in reversed(z)]+[(2,4)]
    a=b=1
    for k,m in s:
        if inv:
            k=m-k
        a,b=a*11**k*7**(m-k),b*7**k*11**(m-k)
        a,b=11*a+7*b,7*a+11*b
    return a,b

def allPairs(n):
    vals=[]
    for z in product(range(5),repeat=n):
        a,b=chain(z)
        assert chain(z,True)==(b,a)
        x=L(v)
        for k in reversed(z):
            x=L(v**(4-2*k)*x)
        assert Q(a,b)==L(x)
        vals.append(Q(a,b))
    assert len(set(vals))==5**n
    # Product mesh in odds, no use of the analytic gap test.
    m=sorted(set(a*b for a,b in combinations_with_replacement(vals,2)))
    g=max((b/a for a,b in zip(m,m[1:])),default=Q(1))
    d=D(7)/11
    R=2*d/((1-d**4)+((1-d**4)**2+4*d**6).sqrt())
    A=((R+d)/(1+d*R))**2
    toD=lambda x:D(x.numerator)/x.denominator
    err=max((toD(m[0])/A).ln(),-(toD(m[-1])*A).ln(),toD(g).ln()/2)
    up=2*(R**(-2)-1)*(D(2)/9)**n
    assert 0<err<=up
    print('n',n,'chain',len(vals),'distinct products',len(m),'max log error %.10e'%err,
          'theorem %.10e'%up,'interior half gap %.10e'%(toD(g).ln()/2))

def embedded(n):
    # Free sites and explicitly intended edges.
    P=set();E=set()
    def path(*points):
        for p,q in zip(points,points[1:]):
            d=tuple((y>x)-(y<x) for x,y in zip(p,q))
            assert sum(abs(k) for k in d)==1
            P.add(p)
            while p!=q:
                r=tuple(x+k for x,k in zip(p,d))
                e=tuple(sorted((p,r)))
                assert e not in E
                E.add(e);P.add(r);p=r
    A=(0,0,0); B=(16,0,0)
    # an extra path closes the two sockets to check shared signs
    path(A,(-8,0,0),(-8,-8,0),(24,-8,0),(24,0,0),B)
    path(A,B)
    bias={}
    Qs=[]
    for s in [-1,1]:
        path(A,(0,0,8*s),(16,0,8*s),B)
        for u in [-1,1]:
            path((8,0,8*s),(8,(n+2)*u,8*s))
            z=[(i*i+2*i+u)%5 for i in range(n)]
            for i,k in enumerate(z):
                bias[8,(i+2)*u,8*s]=s*(2*k-4)
            bias[8,(n+2)*u,8*s]=-s
            if s==1: Qs.append(z)
    V=[(i,j,k) for i,j,k in product(range(-1,2),repeat=3) if abs(i)+abs(j)+abs(k)==1]
    N={p:[tuple(x+y for x,y in zip(p,d)) for d in V] for p in P}
    assert {(p,q) for p in P for q in N[p] if q in P and p<q}==E
    C=Counter(q for p in P for q in N[p] if q not in P)
    S={q:1 for q,x in C.items() if x>1}
    for p in P:
        pv=[q for q in N[p] if C[q]==1]
        j=sum(C[q]>1 for q in N[p])
        if p in bias: assert j==0
        k=bias.get(p,0)+len(pv)-j
        assert 0<=k<=2*len(pv) and k%2==0
        S.update({q:(1 if u<k//2 else -1) for u,q in enumerate(pv)})
    assert set(S)==set(C)
    assert all(sum(S.get(q,0) for q in N[p])==bias.get(p,0) for p in P)
    print('embedded with test cap, n',n,'spins',len(P),'bonds',len(E),'pins',len(S),
          'private signs used for variation',16*n,'shared',sum(c>1 for c in C.values()))
    return Qs

def socket(words):
    # Strip the test cap, evaluate all four endpoint functions directly.
    def walk(a,b,length,m,n):
        x,y=(1,0) if a==1 else (0,1)
        for i in range(1,length+1):
            x,y=11*x+7*y,7*x+11*y
            if 2*i==length:
                x,y=m*x,n*y
        return x if b==1 else y
    a,b=chain(words[0])
    c,d=chain(words[1])
    m,h=a*c,b*d
    F={(x,y):walk(x,y,16,1,1)*walk(x,y,32,m,h)*walk(x,y,32,h,m)
       for x,y in product([-1,1],repeat=2)}
    assert all(g==F[-x,-y] for (x,y),g in F.items())
    H=Q(m-h,m+h); q=t**32
    z=2*q*(1-H*H)/(1+q*q-2*q*H*H)
    assert Q(F[1,1]-F[1,-1],F[1,1]+F[1,-1])==(z+t**16)/(1+z*t**16)
    print('including central return, exact integer endpoint law passed',
          'H %.12f'%H,'exchange %.12e'%z)

def thermal():
    K=D('0.221654626')
    v=(-2*K).exp()
    t=(1-v)/(1+v)
    r=2*v/(1-v**4+((1-v**4)**2+4*v**6).sqrt())
    l=((r+v)/(1+v*r)).ln()
    print('K',K,'t %.12f'%t,'r %.12f'%r,'full log odds radius %.12f'%(-2*l))
    for bits in [20,52,100]:
        n=0
        while 2*(r**(-2)-1)*t**n>D(2)**(-bits): n+=1
        print('bits',bits,'per ray',n,'variable sites in four rays',4*n,
              'variable pins',16*n,'bound %.8e'%(2*(r**(-2)-1)*t**n))
if __name__=='__main__':
    for i in range(1,5): allPairs(i)
    for n in (1,8,25,47): socket(embedded(n))
    thermal()
