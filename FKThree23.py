"""Three uniform cubic spines joined through their common middle ports."""
import sympy as sp
from math import tanh,sqrt,log

def transfer(t,tooth,lengths):
    masks=[0,3,5,6]
    def prod(row,mask):
        return sp.prod(v for i,v in enumerate(row) if mask>>i&1)
    return sp.Matrix([[prod(tooth,p^q)*prod([t**n for n in lengths],q)
                       for q in masks] for p in masks])

def hankel(t,lengths):
    m=transfer(t,[t]*3,lengths)
    v=sp.eye(4)[:,0];seq=[]
    for _ in range(5):
        seq.append(v[0]);v=(m*v).applyfunc(sp.expand)
    return sp.factor(sp.Matrix([[seq[i+j] for j in range(3)] for i in range(3)]).det())
if __name__=='__main__':
    t=sp.symbols('t')
    print('one detour',hankel(t,[1,1,3]))
    x=tanh(.221654626)**2
    trace=1+x+2*x*x
    det=x+2*x*x-3*x**3
    lam=(trace+sqrt(trace**2-4*det))/2
    print('per site three',log(lam)/4)
def build(m,lengths):
    center=(0,0)
    spine=[(-1,0),(1,0),(0,1)]
    directions=[((-1,0),(0,-1)),((1,0),(0,-1)),((0,1),(-1,0))]
    edges=[]
    def add(path):
        for p,q in zip(path,path[1:]):
            assert sum(abs(a-b) for a,b in zip(p,q))==1
            edges.append(tuple(sorted((p,q))))
    for i,(y,z) in enumerate(spine):
        for j in range(m):
            add([(j,*center),(j,y,z)])
        for j in range(m-1):
            k=(lengths[i]-1)//2
            dy,dz=directions[i][j%2]
            pts=[(j,y+l*dy,z+l*dz) for l in range(k+1)]
            pts.extend((j+1,y+l*dy,z+l*dz) for l in range(k,-1,-1))
            add(pts)
    assert len(set(edges))==len(edges)
    nverts=len(set(v for e in edges for v in e))
    assert nverts==4*m+(m-1)*sum(n-1 for n in lengths)
    return edges

def finite(m,lengths):
    from collections import Counter
    es=build(m,lengths)
    paths={es[0][0]:0};used=set()
    for _ in range(len(es)):
        for k,(p,q) in enumerate(es):
            if (p in paths)!=(q in paths):
                if q in paths:p,q=q,p
                paths[q]=paths[p]^(1<<k);used.add(k)
    even=[0]
    for k,(p,q) in enumerate(es):
        if k in used:continue
        mask=paths[p]^paths[q]^(1<<k)
        even.extend([a^mask for a in even])
    assert len(even)==4**(m-1)
    counts=Counter(s.bit_count() for s in even)
    t=sp.Symbol('t')
    M=transfer(t,[t]*3,lengths)
    v=sp.eye(4)[:,0]
    for _ in range(m):v=(M*v).applyfunc(sp.expand)
    assert v[0]==sum(n*t**k for k,n in counts.items())
    print('finite',m,lengths,'edges',len(es),'even supports',len(even))
if __name__=='__main__':
    for ls in ([1,1,1],[1,1,3],[1,3,5]):finite(6,ls)
