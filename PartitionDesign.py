"""Independent finite-torus checks for the two translated cube families."""
from collections import Counter
from itertools import product

bits = list(product(range(2),repeat=3))
def check(L):
    edges,points = Counter(),Counter()
    for p in product(range(L),repeat=3):
        if len({a%2 for a in p})!=1:
            continue
        vs = [tuple((p[i]+r[i])%L for i in range(3)) for r in bits]
        points.update(vs)
        for i,r in enumerate(bits):
            for j in range(3):
                if r[j]==0:
                    edges[(vs[i],j)] += 1
    assert len(edges)==3*L**3 and set(edges.values())=={1}
    assert len(points)==L**3 and set(points.values())=={2}
for size in (4,6,8,10):
    check(size)
print("4, 6, 8, 10 periodic boxes: each bond once; each vertex twice.")
