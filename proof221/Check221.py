"""Three independent checks. No Monte Carlo.
Integer Boltzmann chain, induced nearest-neighbour embedding, and Decimal
controls with every possible first digit. The last check is numerical only.
"""
from collections import Counter
from decimal import Decimal as D, getcontext, localcontext
from fractions import Fraction as Q
from itertools import product
from math import tanh,ceil,log2
getcontext().prec=96

def parallel(x,y):
    return (x+y)/(1+x*y)

def switching(q,H):
    return 2*q*(1-H*H)/(1+q*q-2*H*H*q)

def integer_switch():
    # exp(2K)=11/7, so equal/different bond weights are 11 and 7.
    t=Q(2,9)
    def wire(x,y,length,h):
        v={x:1,-x:0}
        for j in range(1,length+1):
            v={a:11*v[a]+7*v[-a] for a in (-1,1)}
            if 2*j==length:
                # h=+1 selects 3 plus and 1 minus, hence local field +2K.
                v={a:v[a]*11**(2+a*h)*7**(2-a*h) for a in v}
        return v[y]
    for h in (0,1):
        F={(a,b):wire(a,b,80,h)*wire(a,b,80,-h)*wire(a,b,48,0)
           for a,b in product((-1,1),repeat=2)}
        assert all(F[a,b]==F[-a,-b] for a,b in F)
        g=Q(F[1,1]-F[1,-1],F[1,1]+F[1,-1])
        H=2*t*h/(1+t*t)
        assert g==parallel(switching(t**80,H),t**48)
    print('11:7 exact integer weights, all endpoints and both opposite-field settings passed')

def size(h):
    return 2*(32+32*h)+48,32+48*(3**h-1)

def geometry(h=2,n=2):
    W,H=size(h)
    points=set()
    edgecount=0
    sites=[]
    def route(*v):
        nonlocal edgecount
        for p,q in zip(v,v[1:]):
            assert sum(a!=b for a,b in zip(p,q))==1
            i=next(i for i in range(3) if p[i]!=q[i])
            assert abs(p[i]-q[i])>=8
            edgecount+=abs(p[i]-q[i])
            for x in range(min(p[i],q[i]),max(p[i],q[i])+1):
                points.add(p[:i]+(x,)+p[i+1:])
    for x in (0,W):
        route((x,0,0),(x,8*(n+1),0))
    # Fixed caps at both ends for the degree and pinning test only.
    for y in (0,8*(n+1)):
        route((0,y,0),(W,y,0))
    for j in range(1,n+1):
        y=8*j
        def line(*v):
            route(*[(x,y,z) for x,z in v])
        line((0,0),(0,-32),(W,-32),(W,0))
        for x,s in ((0,1),(W,-1)):
            line((x,0),(x,H),(x+32*s,H))
        def node(x,z,k):
            if k==0:
                assert W-2*x==48
                line((x,z),(W-x,z))
                for d in (-16,16):
                    line((x,z),(x,z+d),(W-x,z+d),(W-x,z))
                    sites.append((W//2,y,z+d))
                return
            a=96*3**(k-1)
            for u,s in ((x,1),(W-x,-1)):
                for d in (a,-a):
                    line((u,z),(u,z+d),(u+32*s,z+d))
                line((u,z),(u+8*s,z),(u+8*s,z+a//2),(u+24*s,z+a//2),
                     (u+24*s,z),(u+32*s,z))
            for d in (a,0,-a):
                node(x+32,z+d,k-1)
        node(32,H,h)
    P={x+(y<<12)+(z<<24) for x,y,z in points}
    assert len(P)==len(points)
    marked={x+(y<<12)+(z<<24) for x,y,z in sites}
    assert len(marked)==2*n*3**h
    dirs=(1,-1,4096,-4096,1<<24,-(1<<24))
    assert sum(p+a in P for p in P for a in dirs[::2])==edgecount
    C=Counter(p+a for p in P for a in dirs if p+a not in P)
    first=set()
    hist=Counter()
    for p in P:
        f=[p+a for a in dirs if p+a not in P]
        u=[v for v in f if C[v]>1]
        b=[v for v in f if C[v]==1]
        assert len(f) in (2,4) and 2*len(u)<=len(f)
        if p in marked:
            assert len(f)==4 and len(b)==4
        first.update(u+b[:len(f)//2-len(u)])
        hist[len(f),len(u)]+=1
    assert all(sum(1 if p+a in first else -1 for a in dirs if p+a not in P)==0 for p in P)
    print('induced embedding: levels',h,'rungs',n,'sites',len(P),'bonds',edgecount,
          'pins',len(C),'private controls',len(marked),'outside counts',sorted(hist.items()))

def numeric(h=6,depth=24):
    t=D(19)/20
    c=t**16
    W,H=size(h)
    g=2*t/(1+t*t)
    v=[parallel(switching(t**80,x),t**48) for x in (g,D(0))]
    assert v[0]<v[1]
    for i in range(h):
        r=t**(2*(32+96*3**i))
        a,b=v[0],v[-1]
        def join(x,y,z):
            return parallel(r*x,parallel(r*y,r*z))
        nextv=[join(x,a,a) for x in v]
        nextv.extend(join(x,b,a) for x in v[1:])
        nextv.extend(join(x,b,b) for x in v[1:])
        v=nextv
    # A longer fixed return path improves relative resolution.
    path=2*H+32*h+24
    cap=t**(W+2*path)
    v=[parallel(t**(2*(H+32))*x,cap) for x in v]
    assert len(v)==3**h+1 and all(x<y for x,y in zip(v,v[1:]))
    delta=max(y-x for x,y in zip(v,v[1:]))
    span=v[-1]-v[0]
    assert delta*9<=c*span
    def fixed(a):
        return 2*a/((1-c)+((1-c)**2+4*a*a*c).sqrt())
    def F(a,x):
        return parallel(a,c*x)
    L,U=map(fixed,(v[0],v[-1]))
    assert all(F(a,U)>=F(b,L) for a,b in zip(v,v[1:]))
    worst=absolute=D(0)
    for j in range(1,64):
        target=L+(U-L)*D(j)/64
        x=target
        steps=[]
        for _ in range(depth):
            a=next(a for a in v if F(a,L)<=x<=F(a,U))
            steps.append(a)
            x=(x-a)/(c*(1-a*x))
        for y in [D(0),D(1),cap]:
            tail=y
            # For the endpoint 1 the correction to c**depth can be as
            # small as L itself. Use enough digits to resolve it.
            with localcontext() as ctx:
                if tail==1: ctx.prec=max(96,160-L.adjusted())
                for a in reversed(steps): y=F(a,y)
                delta0=abs(target-y)
                assert delta0<=c**depth
                absolute=max(absolute,delta0)
                if tail==cap: worst=max(worst,delta0/(U-L))
    print('decimal check t=.95 levels',h,'digits',len(v),'width',f'{U-L:.5E}',
          'max relative gap',f'{delta/span:.6E}')
    print('63 targets, depth',depth,'all endpoint tests absolute',f'{absolute:.6E}',
          'bound',f'{c**depth:.6E}','cap relative worst',f'{worst:.6E}')
    ref=0.221654626
    t=tanh(ref)
    c=t**16
    h=ceil(log2(18/c))
    print('reference K',ref,'t',round(t,12),'c',format(c,'.8g'),
          'sufficient levels',h,'leaves',3**h)

if __name__=='__main__':
    integer_switch()
    geometry()
    numeric()
