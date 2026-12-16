"""Three accelerated hits at a site. First two dynamic errors for any dimension.
Independent finite-graph sweeps are compared only after computing the predictions.
"""
from math import comb
from itertools import product
from functools import cache
from Sweep190 import first,grid,finite
from CheckOrbit190 import save,cubic,plane

def closed(n,m):
    r=[1]+[0]*m
    for _ in range(n):
        r=[sum(comb(2*i,2*j)*comb(2*j,j)*r[i-j] for j in range(i+1)) for i in range(m+1)]
    return r
def feedback(D,c):
    m=len(c)-1
    f=[0]*m
    p=[1]+[0]*(2*m)
    for i in range(m):
        assert c[i+1]%D==0
        f[i]=c[i+1]//D-sum(f[j]*c[i-j] for j in range(i))
        p[2*i+1]=D*p[2*i]-f[i]
        p[2*i+2]=D*p[2*i+1]
    a=p[1::2]
    # a[j] counts walks of length 2j+1 which avoid zero after starting at e.
    # f[j] counts first hits after 2j+1 steps.
    b={}
    for j in range(1,m-1):
        triple=sum(f[j-i+1]*a[i-1] for i in range(2,j+1))
        b[j]=-f[j+1]-(2*(j+1)*(D-1)-1)*a[j]-4*D*comb(D,3)*a[j-1]-2*(D-2)*triple
    return dict(degree=D,closed=c,hit=f,avoid=a,next=b)
def periodic(graph):
    if graph=='cube':return grid((2,2,2))
    size=int(graph[1:])
    side=[x%2 for x in range(size)]
    if graph[0]=='C':
        return side,[[(x-1)%size,(x+1)%size] for x in range(size)]
    assert graph[0]=='B'
    return side,[[y for y in range(size) if (x-y)%2] for x in range(size)]
def finite_closed(nb,m):
    p=[1]+[0]*(len(nb)-1)
    c=[1]
    for j in range(2*m):
        p=[sum(p[i] for i in row) for row in nb]
        if j%2:c.append(p[0])
        else:assert not p[0]
    return c

def relative(n,m):
    # Direct killed two-walk computation, excluding coincidences on the lattice.
    D=2*n
    vec=[tuple((1 if i==k else 0)*s for i in range(n)) for k in range(n) for s in (1,-1)]
    def add(x,y):return tuple(v+w for v,w in zip(x,y))
    def sym(x):return tuple(sorted(map(abs,x),reverse=True))
    def ds(x):return [sym(add(x,y)) for y in vec]
    def two(x):
        return [a for z in ds(x) for a in ds(z) if max(a)]
    def common(x):
        return sum(1 for w in ds(x) if sum(w)==1)
    def remaining(k):
        v=[a for a in vec if a!=vec[0]]
        return sum(states(sym(tuple(x-y for x,y in zip(a,b))),k)[0]
                   for i,a in enumerate(v) for b in v[i+1:])
    @cache
    def states(x,k):
        if not k:return 1,-common(x)
        v=[states(a,k-1) for a in two(x)]
        a=sum(row[0] for row in v)
        b=sum(row[1] for row in v)-2*(D-1)*a
        if k==1:b-=4*D*comb(D,3)
        else:b-=4*common(x)*remaining(k-1)
        return a,b
    out=[]
    for k in range(1,m+1):
        a=sum(states(x,k)[0] for x in ds(vec[0]) if max(x))
        b=sum(states(x,k)[1] for x in ds(vec[0]) if max(x))-(D-1)*a-2*remaining(k)
        out.append([a,b])
    states.cache_clear()
    return out

def test():
    bulk={}
    c3=cubic()
    c2=plane(21)
    for n in range(1,13):
        h=feedback(2*n,closed(n,25))
        bulk[n]=h
        u=first(n,7,True,3)
        D=2*n
        assert u[:5]==[0,1,0,h['avoid'][1]+D-2,0]
        assert u[5]==h['next'][1]+4*(n-1)+32*comb(n-1,2)
        if n<=4:
            rows=relative(n,7)
            assert all(a==h['avoid'][i] and b==h['next'][i] for i,(a,b) in enumerate(rows,1))
            if n==3:print('cubic',rows,flush=True)
    tests={}
    for name in ['C4','C6','C8','B6','B8','cube']:
        graph=periodic(name)
        nb=graph[1]
        r=4
        h=feedback(len(nb[0]),finite_closed(nb,2*r+1))
        x=finite(name,r,True,3,graph=graph)
        rec=[]
        for k,z in enumerate(x['rows'],1):
            a,b=h['avoid'][2*k-1],h['next'][2*k-1]
            residual=[v-w for v,w in zip(z['series'],x['static'])]
            assert residual[:4*k+2]==[0]*(4*k-1)+[a,0,b],(name,k,residual[:4*k+2],a,b)
            rec.append([a,b])
        tests[name]=dict(prediction=h,check=rec,raw=x)
        print(name,rec,flush=True)
    save('Walk',dict(infinite=bulk,finite=tests))

if __name__=='__main__':test()
