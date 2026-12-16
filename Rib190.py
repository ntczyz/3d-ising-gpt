"""Dimension recursion for the radius-two ball of a nearest-neighbour bond.
All bond weights are unnormalized integers. A separate coordinate-level
elimination and an enumeration of small volumes verify the complete table.
"""
from itertools import product,combinations_with_replacement
from collections import defaultdict
from math import comb
from fractions import Fraction as F
from functools import cache
from CheckOrbit190 import save

states=list(product(range(2),repeat=2))
def weights(n,t,boundary):
    a,b=t.numerator,t.denominator
    w=(b+a,b-a)
    @cache
    def ext(k,s):
        return w[s]**max(0,2*n-k) if boundary else 1
    def B(s,r):
        return w[s[0]^r[0]]*w[s[1]^r[1]]
    def X(s):return w[s[0]^s[1]]
    @cache
    def single(z):
        return sum(ext(1,u)*w[z^u] for u in range(2))
    @cache
    def along(z,y):
        return sum(ext(2,u)*w[z^u]*w[y^u] for u in range(2))
    @cache
    def double(s,r=None):
        k=2 if r is None else 3
        return sum(ext(k,x)*ext(k,y)*X((x,y))*B(s,(x,y))*(B(r,(x,y)) if r is not None else 1)
                   for x,y in states)
    return B,X,ext,single,along,double

def histogram(n,t,boundary):
    d=n-1
    B,X,ext,single,along,double=weights(n,t,boundary)
    H={(0,0,0,0):1}
    power={(s,r,u):[(double(s,u)*double(r,u))**j for j in range(2*d+1)]
           for s,r in combinations_with_replacement(states,2) for u in states}
    for k in range(d):
        T=defaultdict(int)
        for c,z in H.items():
            for i,j in combinations_with_replacement(range(4),2):
                s,r=states[i],states[j]
                v=z*(1 if i==j else 2)
                for a,m in enumerate(c):v*=power[s,r,states[a]][m]
                e=list(c);e[i]+=1;e[j]+=1
                T[tuple(e)]+=v
        H=T
        assert len(H)==comb(2*k+5,3)
    arr=[]
    for root in states:
        z=0
        for p in states:
            alpha=X(root)*B(p,root)*single(p[0])*single(p[1])
            fields=[X(s)*B(root,s)*double(s)*along(s[0],p[0])*along(s[1],p[1]) for s in states]
            fp=[[u**i for i in range(2*d+1)] for u in fields]
            for c,v in H.items():
                y=alpha*v
                for i,m in enumerate(c):y*=fp[i][m]
                z+=y
        arr.append(z)
    return arr

def ball(n,R):
    # Grow genuine L1 neighbours. No dimension formula is used here.
    x=(0,)*n;y=(1,)+(0,)*(n-1)
    def nb(a):
        for j in range(n):
            for b in (-1,1):yield a[:j]+(a[j]+b,)+a[j+1:]
    A={x:0,y:0}
    for r in range(R):
        for v in [a for a in A if A[a]==r]:
            for z in nb(v):A.setdefault(z,r+1)
    pts=sorted(A,key=lambda a:(A[a],a))
    assert pts[:2]==[x,y]
    ix={a:i for i,a in enumerate(pts)}
    return [[ix[b] for b in nb(a) if b in ix] for a in pts],[A[a] for a in pts]

def physical(n,t,boundary,R=2,peel=True):
    # Sum arbitrary components of the outer layer after fixing an interior.
    adj,level=ball(n,R)
    k=sum(r<R for r in level) if peel else len(adj)
    assert k>=2
    a,b=t.numerator,t.denominator
    w=(b+a,b-a)
    core=[(i,j) for i in range(k) for j in adj[i] if j<i]
    def bit(x,i):return (x>>i)&1
    def weight(bonds,pins):
        return [w[0]**(bonds+pins-i)*w[1]**i for i in range(bonds+pins+1)]
    pins=[(2*n-len(adj[i]) if boundary else 0) for i in range(len(adj))]
    tab=weight(len(core),sum(pins[:k]))
    factors=[]
    rest=set(range(k,len(adj)))
    while rest:
        todo=[rest.pop()];group=[]
        while todo:
            i=todo.pop();group.append(i)
            for j in adj[i]:
                if j in rest:
                    rest.remove(j);todo.append(j)
        assert 1<=len(group)<=2
        link=sorted({j for i in group for j in adj[i] if j<k})
        ids=link+group
        edges=[(ids.index(i),ids.index(j)) for i in group for j in adj[i] if j<i]
        wts=weight(len(edges),sum(pins[i] for i in group))
        read=[0]*(1<<len(link))
        for x in range(1<<len(ids)):
            odd=sum(bit(x,i)^bit(x,j) for i,j in edges)+sum(pins[i]*bit(x,ids.index(i)) for i in group)
            read[x%len(read)]+=wts[odd]
        factors.append((link,read))
    ans=[0]*4
    for x in range(1<<k):
        mask=[bit(x,i) for i in range(k)]
        z=tab[sum(mask[i]^mask[j] for i,j in core)+sum(pins[i]*mask[i] for i in range(k))]
        for link,read in factors:
            z*=read[sum(mask[j]<<i for i,j in enumerate(link))]
        ans[2*mask[0]+mask[1]]+=z
    return ans

def U(arr):return F(arr[0]+arr[3]-arr[1]-arr[2],sum(arr))
def test():
    rows=[]
    for t in (F(109,500),F(1,4),F(0),F(1,2)):
        end=9 if t==F(109,500) else 4
        for n in range(1,end+1):
            levels=[]
            for b in (False,True):
                z=histogram(n,t,b)
                if n<=4:assert z==physical(n,t,b)
                if n<=2:assert z==physical(n,t,b,peel=False)
                x=U(z)
                a=U(physical(n,t,b,1)) if n<=4 else None
                if a is not None:
                    assert (a>=x if b else a<=x)
                    if not b:
                        y=(1+t)*(1+t**3)**(2*n-2);h=(1-t)*(1-t**3)**(2*n-2)
                        assert a==(y-h)/(y+h)
                if n==1 and not b:assert x==t
                levels.append((a,x))
            assert levels[0][1]<=levels[1][1]
            code=lambda x: int(x*10**14) if x is not None else None
            rows.append(dict(t=str(t),n=n,states=comb(2*n+1,3),
                down=[code(z) for z in levels[0]],up=[-code(-z)+(1 if (z*10**14).denominator!=1 else 0)
                     if z is not None else None for z in levels[1]],scale=10**14))
            print(t,n,rows[-1]['down'],rows[-1]['up'],flush=True)
    save('Rib',rows)
if __name__=='__main__':test()
