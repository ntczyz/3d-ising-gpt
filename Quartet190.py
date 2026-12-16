"""Third error coefficient. Triple accelerated updates are replaced by
four hits to delay retention until after the requested order. The pair
recursion has a single four-site excursion at this precision.
"""
from functools import cache
from itertools import combinations, product
from math import comb
from collections import Counter
from CheckOrbit190 import save
from Sweep190 import first,finite
from Walk190 import periodic,finite_closed,feedback,closed

class Space:
    def __init__(self,spec):
        if isinstance(spec,int):
            n=spec
            self.origin=(0,)*n
            self.steps=[tuple(r if i==j else 0 for i in range(n)) for j in range(n) for r in (-1,1)]
            self.root=(self.origin,self.steps[1])
            self.finite=False
            self.D=2*n
        else:
            self.side,self.nb=periodic(spec)
            self.D=len(self.nb[0])
            self.root=(0,1)
            self.finite=True
    def neighbours(self,x):
        if self.finite:return tuple(self.nb[x])
        return tuple(tuple(u+v for u,v in zip(x,t)) for t in self.steps)
    def key(self,x,y):
        if self.finite:return (x,y) if x<y else (y,x)
        return (self.origin,tuple(sorted((abs(i-j) for i,j in zip(x,y)),reverse=True)))

def compute(spec,rounds,check4=False):
    G=Space(spec);D=G.D
    N=cache(G.neighbours)
    key=G.key
    a=1-D
    b=(D-1)*(2*D-3)
    u=-2
    v=8*D-18
    w=16
    @cache
    def common(x,y):
        return len(set(N(x))&set(N(y)))
    @cache
    def base(x,y):
        c=common(x,y)
        L=sum(common(i,j) for i in N(x) for j in N(y))
        return (1,-c,(3*D-2)*c-L)
    @cache
    def edges(x,y,root):
        # P,Q,R for outputs of cardinality two. Higher cardinality at the
        # terminal boundary is contracted against the constant one.
        p=Counter()
        q=Counter()
        r=Counter()
        e=Counter()
        def put(A,B,wa,wb,wc):
            z=set(A)^set(B)
            if len(z)==2:
                z=key(*z)
                p[z]+=wa;q[z]+=wb;r[z]+=wc
            if len(z)==4 and wb:e[tuple(sorted(z))]+=wb
        info=[[((i,),1,a,b) for i in N(x)]+[(t,0,u,v) for t in combinations(N(x),3)]]
        if root:
            info.append([((y,),1,0,0)])
        else:
            info.append([((i,),1,a,b) for i in N(y)]+[(t,0,u,v) for t in combinations(N(y),3)])
        for (A,x0,x1,x2),(B,y0,y1,y2) in product(*info):
            put(A,B,x0*y0,x0*y1+x1*y0,x0*y2+x1*y1+x2*y0)
        M=comb(D,3)
        terminal=(b*(D-1)+v*M+w*comb(D,5) if root else
            (2*b+a*a)*(D**2-common(x,y))+2*(v+a*u)*D*M+
            u*u*(M**2-comb(common(x,y),3))+2*w*D*comb(D,5))
        small={k:(p[k],q[k],r[k]) for k in p.keys()|q.keys()|r.keys() if p[k] or q[k] or r[k]}
        return small,tuple(e.items()),terminal-sum(r.values())
    @cache
    def four(z,m):
        # Four distinct sites of the same colour with m half-steps left.
        if m==0:return 0
        sets=[set(N(x)) for x in z]
        c=lambda i,j:len(sets[i]&sets[j])
        if m==1:
            ans=D**4-sum(c(0,i)*c(j,k) for i,j,k in [(1,2,3),(2,1,3),(3,1,2)])
            ans+=2*len(set.intersection(*sets))
        else:
            ans=0
            for i,j in combinations(range(4),2):
                k,l=sorted(set(range(4))-{i,j})
                coef=c(i,j)
                if coef: ans+=coef*lead(*key(z[k],z[l]),m)
            for l in range(4):
                triple=set.intersection(*(sets[i] for i in range(4) if i!=l))
                for x in triple:
                    for y in sets[l]:
                        if x!=y:
                            ans-=2*lead(*key(x,y),m-1)
        if check4 or (not G.finite and m<=2 and four.cache_info().misses<=16):
            total=0
            for picks in product(*sets):
                out=set()
                for x in picks:out.symmetric_difference_update({x})
                if m==1:total+=bool(out)
                elif len(out)==2:total+=lead(*key(*out),m-1)
            assert ans==total,(spec,z,m,ans,total)
        return ans
    # Only the leading component of length m is needed inside four(). To
    # avoid evaluating data at its own depth, this function computes A alone.
    @cache
    def lead(x,y,m):
        if not m:return 1
        return sum(lead(*key(i,j),m-1) for i in N(x) for j in N(y) if i!=j)
    @cache
    def data(x,y,m,root):
        if m==0:return base(x,y)
        T,E,last=edges(x,y,root)
        A=B=C=0
        for (i,j),(l0,l1,l2) in T.items():
            g0,g1,g2=data(i,j,m-1,False)
            A+=l0*g0
            B+=l0*g1+l1*g0
            C+=l0*g2+l1*g1+l2*g0
        if m==1:
            B+=sum(wt for z,wt in E)
            C+=last
        else:
            C+=sum(wt*four(z,m-1) for z,wt in E)
        if not root:assert A==lead(x,y,m)
        return A,B,C
    # The coefficient run uses whole two-colour sweeps, ending at an edge.
    out=[data(*G.root,2*i,True) for i in range(1,rounds+1)]
    for f in (N,common,base,edges,four,lead,data):f.cache_clear()
    return out

def test():
    rows={}
    for spec in ['C4','C6','C8','B6','B8','cube']:
        R=4
        graph=periodic(spec)
        h=compute(spec,R,True)
        z=finite(spec,R,True,4,graph=graph,extra=2)
        for r,(a,b,c) in enumerate(h,1):
            diff=[i-j for i,j in zip(z['rows'][r-1]['series'],z['static'])]
            assert diff==[0]*(4*r-1)+[a,0,b,0,c]+diff[4*r+4:],(spec,r,diff,a,b,c)
        print(spec,h,flush=True)
        rows[spec]=h
    for n,R in [(1,10),(2,7),(3,6),(4,3)]:
        h=compute(n,R)
        a=feedback(2*n,closed(n,2*R+2))
        for i,(u,v,w) in enumerate(h,1):
            assert a['avoid'][2*i-1]==u and a['next'][2*i-1]==v
        f=first(n,9,True,4)
        assert f[7]==h[0][2]+12*(n-1)+432*comb(n-1,2)+1296*comb(n-1,3)
        print('Z',n,h,flush=True)
        rows['Z'+str(n)]=h
    save('Quartet',rows)
if __name__=='__main__':test()
