from itertools import product, combinations
from OctaSurface23 import octa,tetra,SHIFT

def edge_counts(R):
    pts=set(product(range(-R,R),repeat=3))
    actual=[0]*3
    for inside in [lambda p:octa(p,R), lambda p:tetra(p,R,1),lambda p:tetra(p,R,-1)]:
        cell={p for p in pts if inside(tuple(16*x+s for x,s in zip(p,SHIFT)))}
        for j in range(3):
            actual[j]+=sum(tuple(x+(j==k) for k,x in enumerate(p)) in cell for p in cell)
    return actual
for R in range(1,11):
    closed=edge_counts(R)
    inter=[2*R**3-i for i in closed]
    expect=[4*R*R-2*R]*2+[4*R*R-6*R+3]
    assert inter==expect,(R,inter,expect)
    print(R,inter,sum(closed))
