"""Exact, displacement-by-displacement check in a deep octant.
No estimated momentum samples and no input from fitted shell counts.
"""
from itertools import combinations,product
from pathlib import Path
from collections import Counter
import json
root=Path(__file__).resolve().parent
O=(0,0,0)
axes=((1,0,0),(0,1,0),(0,0,1))
def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))
def neg(x):
    return tuple(-a for a in x)
def out(x):
    return tuple(plus(x,e) for e in axes)
def paths(n):
    a=Counter()
    def walk(v,remaining):
        x=v[-1]
        if remaining==0:
            if sum(x)==0:a[x]+=1
            return
        for t in axes+tuple(map(neg,axes)):
            y=plus(x,t)
            if y not in v and sum(y)<=0:walk(v+(y,),remaining-1)
    walk((O,),n)
    return a
def clean(d):
    return Counter({k:v for k,v in d.items() if v})
def linear(*terms):
    v=Counter()
    for c,p in terms:
        for i,k in p.items():v[i]+=c*k
    return clean(v)
def prod(a,b,walsh=False):
    ans=Counter()
    for x,c in a.items():
        for y,d in b.items():
            ans[x^y if walsh else plus(x,y)]+=c*d
    return clean(ans)
def bar(p):
    return Counter({neg(x):c for x,c in p.items()})
def single(p):
    return Counter({next(iter(x)):c for x,c in p.items() if len(x)==1})
def mult(*args):
    v=Counter({frozenset():1})
    for d in args:v=prod(v,d,True)
    return v
def e(x,k=1):
    return Counter(frozenset(p) for p in combinations(out(x),k))
def H(x):
    return linear((1,e(x,3)),(-1,mult(e(x),e(x,2))))
def W(x):
    return linear((1,e(x,5)),(-1,mult(e(x),e(x,4))),(-1,mult(H(x),e(x,2))))
def encode(a):
    return [[*x,c] for x,c in sorted(a.items())]

def check():
    R,B=paths(2),paths(4)
    a=Counter(axes)
    Z=prod(a,bar(a))
    z2=prod(Z,Z)
    unit=Counter({O:1})
    assert R==linear((1,Z),(-3,unit))
    assert B==linear((2,z2),(-10,Z))
    arm1=single(linear((1,H(O)),*((v,e(d)) for d,v in R.items())))
    arm2=single(linear((1,W(O)),*((v,H(d)) for d,v in R.items()),
              *((v,e(d)) for d,v in B.items()),
              *((-v,mult(e(O),e(O),e(d))) for d,v in R.items())))
    assert arm1==prod(a,linear((1,Z),(-5,unit)))
    assert arm2==prod(a,linear((2,z2),(-15,Z),(13,unit)))
    bridge=Counter()
    # A three-spin monomial is emitted on one arm. Its other two spins
    # may also contract using a common parent in the old half-space.
    for f,w in H(O).items():
        if len(f)!=3:continue
        z=mult(*(e(d) for d in f))
        for u,v in combinations(f,2):
            d=next(iter(f-{u,v}))
            z=linear((1,z),(R[plus(u,neg(v))],e(d)))
        bridge=linear((1,bridge),(w,single(z)))
    a2=prod(a,a)
    assert bridge==linear((-4,a2))
    F=linear((1,prod(a,bar(arm1))),(1,prod(arm1,bar(a))))
    G=linear((1,prod(arm2,bar(a))),(1,prod(a,bar(arm2))),(1,prod(arm1,bar(arm1))))
    J=linear((1,prod(bridge,bar(a2))),(1,prod(a2,bar(bridge))))
    assert F==linear((2,z2),(-10,Z))
    assert G==prod(Z,linear((5,z2),(-40,Z),(51,unit)))
    assert J==linear((-8,z2))
    # Exact recorded polynomials in the three displacement variables.
    obj={k:dict(mass=sum(d.values()),terms=encode(d)) for k,d in
        [('R',R),('B',B),('U',arm1),('W',arm2),('bridge',bridge),
         ('Z',Z),('F',F),('G',G),('J',J)]}
    print({k:v['mass'] for k,v in obj.items()})
    (root/'Symbol185.json').write_text(json.dumps(obj,indent=1)+'\n',encoding='utf8')

if __name__=='__main__':
    assert __debug__
    check()
