"""Translation, proper rotation, and reflection orbits of cubic even animals."""
from collections import Counter
from itertools import combinations, permutations, product

origin = (0,0,0)
steps = [tuple(s if i==j else 0 for i in range(3)) for j in range(3) for s in (-1,1)]
def add(p,q):
    return tuple(a+b for a,b in zip(p,q))
def norm(edges):
    shift = min(v for edge in edges for v in edge)
    def shift_by(v):
        return tuple(x-y for x,y in zip(v,shift))
    return tuple(sorted(tuple(sorted((shift_by(a),shift_by(b)))) for a,b in edges))
def cycle(vertices):
    return norm(list(zip(vertices,vertices[1:]+vertices[:1])))
def catalogue():
    result = set()
    def visit(path):
        for step in steps:
            p=add(path[-1],step)
            if p==origin and len(path)>=4 and path[1]<path[-1]:
                result.add(cycle(path))
            elif p>origin and p not in path and len(path)+sum(map(abs,p))<=8:
                visit(path+[p])
    visit([origin])
    squares = []
    for u,v in combinations(steps,2):
        if any(x*y for x,y in zip(u,v)):
            continue
        corners = [origin,u,add(u,v),v]
        squares.append((set(corners),list(zip(corners,corners[1:]+corners[:1]))))
    for (a,A),(b,B) in combinations(squares,2):
        if a & b == {origin}:
            result.add(norm(A+B))
    return result
def transformations(mirrors):
    for order in permutations(range(3)):
        inversions=sum(order[i]>order[j] for i,j in combinations(range(3),2))
        for signs in product((-1,1),repeat=3):
            if mirrors or signs[0]*signs[1]*signs[2]*(-1)**inversions==1:
                yield order,signs
def canon(edges,mirrors):
    def image(order,signs):
        def tr(p): return tuple(s*p[i] for s,i in zip(signs,order))
        return norm([(tr(p),tr(q)) for p,q in edges])
    return min(image(o,s) for o,s in transformations(mirrors))
if __name__=='__main__':
    shapes=catalogue()
    for k in (4,6,8):
        layer=[s for s in shapes if len(s)==k]
        print(k,len(layer),len({canon(s,False) for s in layer}),
              len({canon(s,True) for s in layer}))
