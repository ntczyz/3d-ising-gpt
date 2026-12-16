"""Test the binary transition against a direct full binary lattice.
Includes the auxiliary Green coefficients, fixed-k bond access and very
large scale queries. Captured data compare byte for byte. No timestamps."""
from collections import Counter
from random import Random
from Dyad194 import *
from Spokes193 import lattice
from Grid193 import save

def data(r):
    L=1<<r
    A,phase,_=lattice(L)
    n=L*L
    def idx(p):return (p[0]%L)+(p[1]%L)*L+(p[2]%L)*n
    def site(i):return (i%L,i//L%L,i//n)
    def plane(v):
        w=0
        for i in bits(v):
            x,y,z=site(i)
            for a,b,_ in J[:4]:
                w^=1<<idx((x+a,y+b,0))
        return w
    def direct(V):
        src=xorall(1<<idx(p) for p in V)
        h=(1<<n)-1
        v=w=t=0
        for j in range(1,L-1):
            v,w=w,((src>>(n*j))&h)^v^plane(w)
            t|=w<<((j+1)*n)
        if A(t,1)!=src:return 0
        return (-1)**phase(t)
    return A,site,plane,direct

def trial(r):
    gen=Random(800+r)
    L=1<<r;A,site,plane,direct=data(r)
    hist=Counter(); mark=Counter()
    m=L*L
    v,w=0,1
    green=0
    for z in range(L):
        for i in range(m):
            target=site(i+m*z)
            ans=at_green(r,target,O)
            assert ans==((v>>i)&1)
            green+=1
        v,w=w,plane(w)^v
    tests=0
    def test(V):
        result=spin(r,V)
        assert result==direct(V),(r,V,result,direct(V))
        hist[result]+=1
    for _ in range(90):
        V=[site(gen.randrange(L**3)) for _ in range(gen.randrange(0,11))]
        test(V)
        y=xorall(1<<gen.randrange(L**3) for i in range(gen.randrange(1,4)))
        test([site(i) for i in bits(A(y,1))])
    for _ in range(140):
        x=site(gen.randrange(L**3));a=1<<gen.randrange(r-1)
        V=[tuple(b+a*c for b,c in zip(x,h)) for h in J]
        axes=[gen.randrange(3)]*6
        if gen.randrange(3)==1:axes[0]=(axes[0]+1)%3
        if gen.randrange(4)==0:
            V+=[O,O]
            axes+=[1,1]
        ref=direct(V+[tuple(x+(i==j) for i,x in enumerate(v)) for v,j in zip(V,axes)])
        ans=moment_entry(r,V,axes)
        assert ref==ans
        mark[ans]+=1
        tests+=1
    return dict(L=L,checks=sum(hist.values())+tests,spins=sorted(hist.items()),bonds=sorted(mark.items()),
                green_entries=green)

def giant(r):
    k=(1<<(r-2))-1
    S=[tuple(k*i for i in d) for d in J]
    a=1<<(r-2)
    V=[tuple(a*i for i in d) for d in J]
    h=tuple((1<<r)-i for i in (1,2,3))
    R=[tuple(w+t for w,t in zip(h,x)) for x in V]
    ans=spin(r,R,True)
    b=moment_entry(r,R,[2]*6)
    cross=spin(r,S,True)
    assert ans[0]==1 and b==-1 and cross[0]==0
    return dict(r=r,spins=ans,translated_bonds=b,preceding_radius=cross)
def build():
    if not __debug__:raise RuntimeError('run with assertions')
    results=[trial(r) for r in range(2,6)]
    print(results,flush=True)
    examples=[giant(r) for r in (8,32,256,1024)]
    print(examples,flush=True)
    return dict(direct=results,large=examples)
if __name__=='__main__':save('Check194',build())
