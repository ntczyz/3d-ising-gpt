"""Independent spin-state transfer and connected pair-partition checks.
The expansion coordinate k here is the vertical *coupling*, not tanh k.
Horizontal bond activities are rational and may differ or have either sign.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod,factorial as fac,comb
from collections import Counter
from Winding189 import parts,incidence,lifts
from Build189 import save

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mul(a,b):
    t=list(zip(*b))
    return [[dot(i,j) for j in t] for i in a]
def trace(a):return sum(v[i] for i,v in enumerate(a))
def trmul(a,b):return sum(v*w for r,c in zip(a,zip(*b)) for v,w in zip(r,c))
def add(a,b,c=1):
    return [[v+c*w for v,w in zip(i,j)] for i,j in zip(a,b)]
def scale(a,k):
    return [[k*v for v in row] for row in a]
def identity(n):return [[int(i==j) for i in range(n)] for j in range(n)]
def powers(a,m):
    out=[identity(len(a))]
    for j in range(m):out.append(mul(out[-1],a))
    return out
def logarithm(v):
    assert v[0]==1
    z=[F(0)]
    for n in range(1,len(v)):
        z.append(v[n]-sum(j*z[j]*v[n-j] for j in range(1,n))/F(n))
    return z
class Plane:
    def __init__(self,n,edges):
        self.n=n
        self.edges=edges
        self.spins=list(product((-1,1),repeat=n))
        self.weights=[prod(b+a*x[i]*x[j] for i,j,a,b in edges) for x in self.spins]
        self.total=sum(self.weights)
        self.M=[[dot(x,y) for y in self.spins] for x in self.spins]
    def kernel(self,m):
        return [[a**m*w for a,w in zip(row,self.weights)] for row in self.M]
    def bulk(self,N):
        # Eigenvector normalized to have mean 1 under the uncoupled plane.
        lam=[F(1)]
        p=[[F(1)]*len(self.weights)]
        J=[None]+[self.kernel(i) for i in range(1,N+1)]
        for n in range(1,N+1):
            v=[F(0)]*len(p[0])
            for j in range(1,n+1):
                if j%2:continue
                v=[r+dot(a,p[n-j])/(self.total*fac(j)) for r,a in zip(v,J[j])]
            lam.append(dot(v,self.weights)/self.total)
            for i in range(1,n+1):
                v=[a-lam[i]*b for a,b in zip(v,p[n-i])]
            assert dot(v,self.weights)==0
            p.append(v)
        return lam,logarithm(lam)
    def cycles(self,N,periods):
        # Factorial-weighted powers. Odd and even sectors have zero product.
        n=len(self.weights)
        plain=[self.kernel(i) for i in range(N+1)]
        out={}
        for parity in (0,1):
            powr={j:plain[j] for j in range(parity,N+1,2)}
            for H in range(2,max(periods)+1):
                old=powr
                powr={}
                for j in range(H*parity,N+1,2):
                    v=[[0]*n for _ in range(n)]
                    for i in range(parity,j-(H-1)*parity+1,2):
                        v=add(v,mul(old[j-i],plain[i]),comb(j,i))
                    powr[j]=v
                if H in periods:
                    s=out.setdefault(H,[F(0)]*(N+1))
                    for j,x in powr.items():s[j]+=F(trace(x),self.total**H*fac(j))
        return {i:[x/i for x in logarithm(t)] for i,t in out.items()}
    @lru_cache(None)
    def moment(self,variables):
        return F(sum(w*prod(x[i] for i in variables) for w,x in zip(self.weights,self.spins)),self.total)
    def cumulant(self,var):
        return self.cum(tuple(sorted(var)))
    @lru_cache(None)
    def cum(self,var):
        t=self.moment(var)
        for p in parts(tuple(range(len(var)))):
            if len(p)>1:
                t-=prod(self.cumulant(tuple(var[i] for i in block)) for block in p)
        return t
    def contract(self,m):
        d={}
        for p in parts(tuple(range(m))):
            for q in parts(tuple(range(m))):
                g,word=incidence(p,q,m)
                count=lifts(g,0)
                if count==0:continue
                name=tuple(sorted((tuple(sorted(map(len,p))),tuple(sorted(map(len,q)))))),word
                if name not in d:d[name]=[p,q,0]
                d[name][2]+=count
        # m<=6 only. Within a class all diagrams are isomorphic.
        assert len(d)=={2:1,4:3,6:7}[m]
        ans=F(0)
        for p,q,count in d.values():
            val=sum(prod(self.cumulant(tuple(v[i] for i in block)) for block in p+q)
                    for v in product(range(self.n),repeat=m))
            ans+=val*count/F(2*fac(m-1))
        return ans
    def winding(self,periods,lam,log,cyc):
        G=[[self.moment((i,j)) for j in range(self.n)] for i in range(self.n)]
        V=powers(G,max(periods)+2)
        J=list(product(range(self.n),repeat=3))
        W=[[self.moment(tuple(sorted((i,)+u))) for u in J] for i in range(self.n)]
        U=mul(W,list(zip(*W)))
        F1=add(scale(U,F(1,6)),V[2],-trace(V[2])/2)
        JJ=[[-self.cumulant((i,)+u)/2 for u in J] for i in range(self.n)]
        R=[[sum(G[a][b]*self.cumulant((i,j,a,b))/(-2) for a,b in product(range(self.n),repeat=2))
                 for j in range(self.n)] for i in range(self.n)]
        J2=mul(JJ,list(zip(*JJ)))
        assert F1==add(add(add(V[4],mul(G,R),-1),mul(R,G),-1),J2,F(2,3))
        assert 3*trace(V[4])-4*trmul(G,R)+F(2,3)*trace(J2)==4*log[4]
        A=scale(self.kernel(1),F(1,self.total))
        B=scale(self.kernel(3),F(1,6*self.total))
        C=scale(self.kernel(5),F(1,120*self.total))
        N1=add(B,A,-lam[2])
        N2=add(add(C,B,-lam[2]),A,lam[2]**2-lam[4])
        X=powers(A,max(periods))
        results={}
        for H in periods:
            delta=[a-b for a,b in zip(cyc[H],log)]
            assert not any(delta[:H])
            assert delta[H]==trace(V[H])/H
            assert delta[H+2]==trmul(V[H-2],F1)==trmul(X[H-1],N1)
            if H>=6 and len(delta)>H+4:
                P=[mul(N1,X[i]) for i in range(H-1)]
                term=trmul(X[H-1],N2)+sum(trmul(P[i],P[H-2-i]) for i in range(H-1))/2
                assert delta[H+4]==term
            results[H]=[str(x) for x in delta[H:min(2*H,len(delta)):2]]
        return results

def run():
    data=[]
    cases=[(1,[]),(2,[(0,1,2,7)]),(3,[(0,1,1,5),(1,2,2,9)]),
           (4,[(0,1,2,9),(1,2,2,9),(2,3,2,9),(3,0,2,9)]),
           (4,[(0,1,1,7),(1,2,1,3),(2,3,-1,5),(0,3,2,11),(0,2,1,4)])]
    for n,e in cases:
        P=Plane(n,e)
        periods=[4,6,8,10]
        lam,log=P.bulk(12)
        cyc=P.cycles(12,periods)
        for m in (2,4,6):
            assert P.contract(m)==m*log[m]
        results=P.winding(periods,lam,log,cyc)
        data.append(dict(n=n,edges=e,log=[str(v) for v in log],delta=results))
        print(n,len(e),'ok',flush=True)
    save('Trace',data)
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    run()
