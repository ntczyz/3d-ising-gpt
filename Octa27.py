"""Exact sign-chamber labels on the shifted cubic lattice, independent from spectral estimates."""
from itertools import product
from OctaSurface23 import octa,tetra,offset,SHIFT

def label_oct(p,r):
    cs=[tuple((t*r if k==i else 0) for k in range(3)) for i in range(3) for t in (-1,1)]
    cells=[i for i,c in enumerate(cs) if octa(offset(p,c),r)]
    for i,s in enumerate(product((-1,1),repeat=3),6):
        if tetra(tuple(x*y for x,y in zip(p,s)),r,1):
            cells.append(i)
    assert len(cells)==1
    return cells[0]

def label_tet(p,r):
    corners=[(0,0,0),(0,r,r),(r,0,r),(r,r,0)]
    cells=[i for i,c in enumerate(corners) if tetra(offset(p,c),r,1)]
    if octa(offset(p,(r,r,r)),r):
        cells.append(4)
    assert len(cells)==1
    return cells[0]

def audit(r,octahedron):
    marks={}
    values={}
    for x in product(range(-2*r-1,2*r+2),repeat=3):
        p=tuple(16*i+j for i,j in zip(x,SHIFT)); a,b,c=p
        if octahedron:
            if not octa(p,2*r):continue
            sig=tuple(s*a+t*b+c>0 for s,t in product([-1,1],repeat=2))
            label=label_oct(p,r)
        else:
            if not tetra(p,2*r,1):continue
            sig=tuple(t>32*r for t in (a+b-c,a-b+c,-a+b+c,64*r-a-b-c))
            label=label_tet(p,r)
        marks[x]=sig,label
        assert values.setdefault(sig,label)==label
    assert len(set(values.values()))==len(values)
    separate=multi=0
    for x,(u,a) in marks.items():
        for i in range(3):
            y=tuple(k+(j==i) for j,k in enumerate(x))
            if y not in marks:continue
            v,b=marks[y]
            changes=sum(s!=t for s,t in zip(u,v))
            assert (a!=b)==bool(changes)
            separate+=bool(changes)
            multi+=changes>=2
    print(r,'O' if octahedron else 'T',separate,multi)
if __name__=='__main__':
    for r in range(1,6):
        for octahedron in (True,False):
            audit(r,octahedron)
