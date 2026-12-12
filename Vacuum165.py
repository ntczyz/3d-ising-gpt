"""Exact port identities. Polynomial arithmetic over the rationals, no temperature sampling."""
from pathlib import Path
from collections import Counter
from itertools import combinations_with_replacement
import json
from sympy import Matrix, Symbol, Poly, cancel, factor, eye, gcd, gcd_list
from Gate165 import cube, parity, pf_test, mul
from Vacuum165Star import basis

t = Symbol("t")
q = t**2
A, B = 1+q, 1-q
h, u = B/A, 2*q/A
D, E = h**2+2*u**2, 1+u**2
scale = A**4


def poly(v):
    return sum(c*t**i for i,c in enumerate(v))


def identical(a,b):
    assert cancel(a-b)==0, (a,b)


def physical(w):
    table = {
        0:D,
        3:t*(2*u+h**3),
        5:u*E,
        15:q*(2-h**2+h**4),
        18:t*u*(2+h**3),
        23:2*t*u,
        27:q*(2-h**2),
        63:t**3*(2+2*h-h**3),
        85:u**2*(2+h**2),
        95:q*u*(h**2+2*h+2),
        123:t*u*(2-h**3),
        255:q**2*(3*h**2+4*h+2),
    }
    index = {r:w.index(r) for r in w if any(r)}
    assert len(index)==12 and set(index.values())==set(table)
    for i,v in table.items():
        identical(poly(w[i]),scale*v)
    # Compare every even boundary after the exact coordinate permutation 165 -> 164.
    bit = [0,1,3,2,6,7,5,4]
    old = json.loads(Path(__file__).with_name('Weight164.json').read_text(encoding='utf8'))
    for row in old['boundary']:
        j = sum(((row['mask']>>k)&1)<<i for i,k in enumerate(bit))
        assert list(w[j])==row['coefficients']
    for i,j,k in [(15,85,27),(5,95,27),(18,123,23)]:
        identical(poly(w[i])+poly(w[j]),2*poly(w[k]))
    assert Matrix([w[i] for i in table]).rank()==9
    # Two cubes sharing one corner. Parity fixes its value.
    groups = [set(w[i] for i in range(b,256,2) if any(w[i])) for b in (0,1)]
    joined = {mul(x,y) for g in groups for x,y in combinations_with_replacement(g,2)}
    assert len(joined)==77 and len(basis(sorted(joined)))==21
    classes = [dict(mask=i, count=w.count(w[i]), raw=str(factor(poly(w[i]))),
                    masks=[j for j,p in enumerate(w) if p==w[i]]) for i in table]
    return dict(classes=classes, rank=9, joined_classes=len(joined), joined_rank=21)


def sector(g,s):
    assert not pf_test(g)
    assert not pf_test([g[m^29] for m in range(256)])
    p = [poly(v) for v in g]
    identical(p[0],scale*(D if not s else h**2*E))
    identical(p[29],scale*(-t*u*h**3 if not s else 2*t*u))
    assert gcd(p[0],p[29])==1
    same = [0,t*(2*u+h**3),u*E,t*(2*u+h**3)] if not s else [0,t*h**2,0,-t*h**2]
    # In circular order on each face the upper triangular entries depend only on j-i.
    for i in range(8):
        for j in range(i+1,8):
            if i//4==j//4:
                identical(p[(1<<i)|(1<<j)],scale*same[j-i])
    N = Matrix([[0,1,0,2*s-1],[1,0,1,0],[0,1,0,1],[2*s-1,0,1,0]])
    C = Matrix(4,4,lambda i,j:p[(1<<i)|(1<<(7-j))])
    raw = ((t*h**2*(1+u)*eye(4)+u*h**2*N) if not s else
           (t*(2*u+h**3)*eye(4)+u*E*N+t*u*(2+h**3)*(N**2-2*eye(4))/2))
    # Diagonal and two-step opposite couplings for the periodic sector.
    for v in C-scale*raw:
        identical(v,0)
    back = (A**2+4*q**2)*eye(4)-2*t*A*N+q*B*N**2
    for v in C*back-p[0]*t*B**2*eye(4):
        identical(v,0)
    identical(C.det(),p[0]**2*t**4*B**8)
    groups = {}
    for i in range(8):
        for j in range(i+1,8):
            m = (1<<i)|(1<<j)
            groups.setdefault(g[m],[]).append([i,j])
    return dict(sector=s, vacuum=str(factor(p[0])), anchor=str(factor(p[29])),
                pair_gcd=str(factor(gcd_list([poly(v) for v in groups]))),
                pairs=[dict(ports=ij, raw=str(factor(poly(v))),
                            ratio=str(factor(poly(v)/p[0]))) for v,ij in groups.items()])


def main():
    w,a = cube(1),cube(-1)
    data = physical(w)
    data['sectors'] = [sector([w[m] if parity(m)==s else a[m] for m in range(256)],s)
                       for s in (0,1)]
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print('12 classes, rank 9. Both sectors, both pivots, all pairs and inverse identities verified.')


if __name__ == '__main__':
    main()
