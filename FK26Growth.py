"""Uniform-K moving three-comb. All the detours use actual cubic unit bonds."""
from fractions import Fraction as F
from math import log,log1p
from Trial17Perron import endpoints
import numpy as np

def root(a,alt):
    x=1-a
    u,v=a,a*a
    def value(z):
        common=1/(z-x)+v/(z-x*v)
        if alt:
            moving=(z*(u+v)+2*x*u*v)/(z*z-x*x*u*v)
        else:
            moving=u/(z-x*u)+v/(z-x*v)
        return a*(common+moving)-1
    lo,hi=F(1),F(4)
    assert value(lo)>0>value(hi)
    for _ in range(110):
        mid=(lo+hi)/2
        if value(mid)>=0:lo=mid
        else:hi=mid
    return lo,hi

def matrix(t,letter):
    a=t*t
    r=[1]+([a,a*a,a*a] if letter=='A' else [a*a,a,a*a])
    return np.array([[r[j]*(1 if i==j else a) for j in range(4)] for i in range(4)],dtype=object)

def construct(word):
    # A means slow C, B means slow B. Add detours on m-1 intervals.
    m=len(word)
    core=((0,0),(-1,0),(1,0),(0,1))
    edges=[]
    def path(points):
        for p,q in zip(points,points[1:]):
            assert sum(abs(a-b) for a,b in zip(p,q))==1
            edges.append(tuple(sorted((p,q))))
    for j in range(m):
        for p in core[1:]:path([(j,*core[0]),(j,*p)])
        if j+1==m:break
        slow=core[3 if word[j]=='A' else 2]
        helper=(1,1) if j%2==0 else ((-1,1) if word[j]=='A' else (2,0))
        for p in core[1:]:
            path([(j,*p)]+([(j,*helper),(j+1,*helper)] if p==slow else [])+[(j+1,*p)])
    assert len(set(edges))==len(edges)
    assert len({x for e in edges for x in e})==4*m+2*(m-1)
    return edges

def check(word):
    es=construct(word)
    paths={es[0][0]:0};used=set()
    for _ in range(len(es)):
        for k,(p,q) in enumerate(es):
            if (p in paths)!=(q in paths):
                if q in paths:p,q=q,p
                paths[q]=paths[p]^(1<<k);used.add(k)
    even=[0]
    for k,(p,q) in enumerate(es):
        if k not in used:
            chord=paths[p]^paths[q]^(1<<k)
            even.extend([x^chord for x in even])
    assert len(even)==4**(len(word)-1)
    t=F(9,41)
    v=np.array([1,0,0,0],dtype=object)
    for i in reversed(word):v=matrix(t,i)@v
    assert v[0]==sum(t**x.bit_count() for x in even)

if __name__=='__main__':
    L,H=endpoints()
    roots=[(root(L**2,i)[0],root(H**2,i)[1]) for i in (False,True)]
    for typ,(l,h) in zip(('homogeneous','alternating'),roots):
        print(typ,float(l),float(h),'net per site',log(float(l))/6,log(float(h))/6)
    (u,U),(v,V)=roots
    print('per-column gap',log1p(float(u/V-1)),log1p(float(U/v-1)))
    print('dense word-independent lower',log1p(float(L**6+2*L**8))/12)
    for w in ('AAAAA','ABABA','AABBA','BABAA','BBBBB'):check(w)
def log_interval(r):
    y=(r-1)/(r+1)
    assert 0<=y<1
    q=2*sum(y**(2*j+1)/F(2*j+1) for j in range(7))
    return q,q+2*y**15/(15*(1-y*y))

if __name__=='__main__':
    gap=(log_interval(u/V)[0],log_interval(U/v)[1])
    assert F(46641187299,10**16)<gap[0]<=gap[1]<F(46641187301,10**16)
    hnet=(log_interval(u)[0]/6,log_interval(U)[1]/6)
    anet=(log_interval(v)[0]/6,log_interval(V)[1]/6)
    assert F(20545892807,10**15)<hnet[0]<=hnet[1]<F(20545892809,10**15)
    assert F(19768539685,10**15)<anet[0]<=anet[1]<F(19768539687,10**15)
