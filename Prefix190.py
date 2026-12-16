"""FK three-letter expansion, coefficients before q=(1-t)/(1+t).
Test simultaneous high/low degree control by exact counts and a direct Gibbs sum.
"""
from collections import defaultdict,Counter
from functools import cache
from fractions import Fraction as F
from CheckOrbit190 import save
from itertools import product

def wiring(E,mask,wire):
    vertices=1+max(max(e) for e in E)
    par=list(range(vertices))
    def join(x,y):
        a,b=par[x],par[y]
        if a!=b:
            for i in range(vertices):
                if par[i]==a:par[i]=b
    for v in wire:join(v,wire[0])
    for j,(x,y) in enumerate(E):
        if mask>>j&1:join(x,y)
    return par

def prefix(E,batches,wire,A,high):
    @cache
    def gate(i,z):
        a,b=E[i]
        par=wiring(E,z,wire)
        return par[a]==par[b]
    @cache
    def ok(z):
        par=wiring(E,z,wire)
        return not any(v%2 for v in Counter(par[x] for x in A).values())
    # batches are listed from the observation to the past.
    start=(1<<len(E))-1 if high else 0
    dist={(start,0,0):1}
    for k in reversed(batches):
        for i in range(k):
            new=defaultdict(int);bit=1<<i
            for (m,a,b),v in dist.items():
                r=m&~bit
                new[r|bit,a+1,b]+=v
                new[r,a,b+1]+=v
                new[r|bit if gate(i,r) else r,a+1,b+1]+=v
            dist=new
    assert sum(dist.values())==3**sum(batches)
    z=Counter()
    for (m,a,b),v in dist.items():
        if ok(m):z[a,b]+=v
    gate.cache_clear()
    ok.cache_clear()
    return z

def pad(z,n):
    for _ in range(n):
        r=Counter()
        for (a,b),v in z.items():
            r[a+1,b]+=v;r[a,b+1]+=v;r[a+1,b+1]+=v
        z=r
    return z

def diff(a,b):
    z=a.copy()
    z.subtract(b)
    assert min(z.values(),default=0)>=0
    return +z

def exact(E,A,t,wire=()):
    N=1+max(max(e) for e in E)
    q=(1-t)/(1+t)
    u=v=0
    for cfg in product(range(2),repeat=N):
        if any(cfg[i]!=cfg[wire[0]] for i in wire):continue
        weight=q**sum(cfg[i]!=cfg[j] for i,j in E)
        u+=weight*(-1)**sum(cfg[i] for i in A)
        v+=weight
    return u/v

def evaluate(z,t):
    q=(1-t)/(1+t)
    assert q+t+t*q==1
    return sum((v*t**a*q**b for (a,b),v in z.items()),F(0))

def check(label,cases,A):
    L=Counter()
    U=Counter({(0,0):1})
    hist=[]
    cnt=[]
    for j,(E,wire) in enumerate(cases,1):
        k=len(E);cnt.append(k)
        lo=prefix(E,cnt,(),A,False)
        hi=prefix(E,cnt,wire,A,True)
        yes=diff(lo,pad(L,k));no=diff(pad(U,k),hi)
        gap=diff(hi,lo)
        assert all(min(a,b)>=j for a,b in gap)
        assert all(min(a,b)>=j-1 for a,b in set(yes)|set(no))
        if j==1:
            # For one finite sweep, direct confirmation by comparison with a spin sum below.
            assert sum(gap.values())+sum(yes.values())+sum(no.values())==3**k
        for t in [F(0),F(1,11),F(109,500),F(1,2),F(9,10),F(1)]:
            a,b=evaluate(lo,t),evaluate(hi,t)
            m=exact(E,A,t)
            p=exact(E,A,t,wire)
            assert 0<=a<=m<=p<=b<=1
            assert b-a==evaluate(gap,t)
            if t==F(109,500):bounds=[str(x) for x in (a,m,p,b)]
        t=F(109,500)
        print(label,j,len(E),sum(cnt),len(gap),*(round(float(F(u)),7) for u in bounds),flush=True)
        row=dict(layers=j,edges=k,letters=sum(cnt),open_words=sum(yes.values()),
                 shut_words=sum(no.values()),undecided=sum(gap.values()),
                 min_hot=min((a for a,b in gap),default=None),
                 min_cold=min((b for a,b in gap),default=None),
                 near_t=bounds)
        if label=='ladder' or (j<=2 and label=='square'):
            for key,P in [('yes',yes),('no',no),('uncertain',gap)]:
                row[key]=[[a,b,v] for (a,b),v in sorted(P.items())]
        hist.append(row);L,U=lo,hi
    return hist

def test():
    rung=[(0,1)]
    ladder=[]
    for r in range(1,4):
        a,b=2*r,2*r+1
        rung=rung+[(a-2,a),(b-2,b),(a,b)]
        ladder.append((rung,(a,b)))
    c4=ladder[0][0]
    cube=[(x,x^(1<<i)) for x in range(8) for i in range(3) if not x>>i&1]
    rows={}
    for name,E,m,A in [('square',c4,6,[0,1]),('leaves',c4,4,[0,1,2,3]),
                       ('two_squares',ladder[1][0],3,[0,1]),
                       ('cube',cube,1,[0,1]),('cube_four',cube,1,[0,3,5,6])]:
        rows[name]=check(name,[(E,())]*m,A)
    rows['ladder']=check('ladder',ladder,[0,1])
    save('Prefix',rows)
if __name__=='__main__':test()
