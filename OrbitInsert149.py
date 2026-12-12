"""Integer checks for correlations from marked positive returns.
The energy and the gate code do not share contraction routines."""
from fractions import Fraction
from itertools import product
from collections import defaultdict
from pathlib import Path
from math import log
import json
a,b=19,17
u,v=a**4,b**4
assert (u+v)%2==0
def gates(n,edges,marks,include_sign=False):
    def horizontal(d):
        for i,j in edges:
            z=defaultdict(int)
            ij=(1<<i)|(1<<j)
            for (A,G),w in d.items():
                if ((G>>i)^(G>>j))&1:
                    z[A,G]+=w*(a*b)**2
                else:
                    z[A,G]+=w*((u+v)//2)
                    z[A^ij,G]+=w*((u-v)//2)
            d=z
        return d
    def vertical(d):
        for i in range(n):
            z=defaultdict(int)
            for (A,G),w in d.items():
                if (A>>i)&1:
                    z[A,G]+=w*(u*u-v*v)
                else:
                    z[A,G]+=w*(u*u+v*v)
                    z[A,G^(1<<i)]+=w*(2*u*v)
            d=z
        return d
    d={(0,0):1}
    for x,y in marks:
        d={(A^x^y,G):(-w if include_sign and (G&y).bit_count()%2 else w) for (A,G),w in d.items()}
        d=horizontal(vertical(horizontal(d)))
    return d.get((0,0),0)*(1<<n),len(d)
def full_marks(marks):
    """At time 0 the left/right inserts coincide. Positions k and -k thereafter."""
    full=[0]*(2*len(marks))
    for j,(x,y) in enumerate(marks):
        full[j]^=x
        full[-j]^=y
    return full

def direct(n,edges,marks):
    # Enumerate a periodic cylinder in the original spins.
    m=2*len(marks)
    mask=sum(x<<(n*i) for i,x in enumerate(full_marks(marks)))
    e=[(n*l+i,n*l+j) for l in range(m) for i,j in edges]
    e.extend((n*l+i,n*((l+1)%m)+i) for l in range(m) for i in range(n))
    weights=[u**(len(e)-r)*v**r for r in range(len(e)+1)]
    total=0
    for c in range(1<<(n*m)):
        r=sum(((c>>i)^(c>>j))&1 for i,j in e)
        total+=(-1 if (mask&c).bit_count()%2 else 1)*weights[r]
    return total

def cylinder(n,edges,marks):
    from numpy import array,trace,eye
    states=range(1<<n)
    h=[sum(((s>>i)^(s>>j))&1 for i,j in edges) for s in states]
    D=[(a*a)**(len(edges)-k)*(b*b)**k for k in h]
    T=array([[D[x]*D[y]*u**(n-(x^y).bit_count())*v**(x^y).bit_count() for y in states] for x in states],dtype=object)
    out=eye(len(states),dtype=object)
    for m in full_marks(marks):
        sig=array([(-1)**((s&m).bit_count()) for s in states],dtype=object)
        out=(out*sig)@T
    return int(trace(out))
def record(n,edges,name,m,sets):
    out=[]
    den=gates(n,edges,[(0,0)]*m)[0]
    for marks in [[(0,0)]*m]+sets:
        assert len(marks)==m
        true,count=gates(n,edges,marks,True)
        folded=cylinder(n,edges,marks)
        assert true==folded
        if 2*n*m<=16:
            assert true==direct(n,edges,marks)
        unsigned=gates(n,edges,marks,False)[0]
        assert unsigned>=true>=0
        ratio=Fraction(true,den)
        out.append(dict(inserts=marks,time_masks=full_marks(marks),raw=true,states=count,
                     ratio=str(ratio),value=float(ratio),ignore_right_sign=float(Fraction(unsigned,den)),
                     transfer_check=True,brute_check=2*n*m<=16))
    print(name,[(round(d['value'],9),round(d['ignore_right_sign'],9)) for d in out])
    return dict(graph=name,n=n,edges=edges,layers=2*m,checks=out)
if __name__=='__main__':
    samples=[]
    for n,e,name in [(4,[(0,1),(0,2),(0,3)],'star'),(4,[(0,1),(0,2),(1,3),(2,3)],'square'),
                     (3,[(0,1),(1,2),(2,0)],'odd-cycle'),
                     (6,[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)],'2x3')]:
        samples.append(record(n,e,name,2,[[(3,0),(0,0)],[(1,0),(2,0)],[(3,0),(6,0)],
                                               [(1,0),(0,0)],[(0,0),(1,2)]]))
    samples.append(record(4,[(0,1),(0,2),(0,3),(1,2)],'fork-and-triangle',4,
                   [[(1,0),(2,0),(4,0),(8,0)],[(0,0),(1,2),(0,0),(4,8)],[(0,0),(2,0),(0,0),(0,2)]]))
    assert any(s['value']!=s['ignore_right_sign'] for g in samples for s in g['checks'])
    data=dict(expK=str(Fraction(a*a,b*b)),t=str(Fraction(u-v,u+v)),K=2*log(a/b),samples=samples)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2),encoding='utf8')

