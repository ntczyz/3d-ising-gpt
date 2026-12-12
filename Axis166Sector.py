"""Keep t symbolic inside two complete three-flag sectors of the 4-cube torus."""
from collections import Counter
import json
from pathlib import Path
from math import prod
from Gate165 import cube
from Axis166 import generators, grid

CORNERS=((0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,1,1),(1,1,1),(1,0,1),(0,0,1))
W=cube(1)
polys=sorted(set(W[m] for m in range(256) if m.bit_count()%2==0))
kind={m:polys.index(W[m]) for m in range(256) if m.bit_count()%2==0}


def flags(m):
    assert m in kind
    return sum(((m&b).bit_count()%2)<<i for i,b in enumerate((0x66,0x3c,0xf)))


def structure():
    groups={}
    for mask,t in kind.items():
        d=flags(mask).bit_count()
        groups.setdefault((d,mask.bit_count()),set()).add(t)
    assert all(len(types)==1 for (d,k),types in groups.items() if d)
    return {str(k):sorted(v) for k,v in groups.items()}


def sector(offset):
    labels,rows=generators((2,2,2))
    assert len(labels)==16
    masks=[]
    for d in (0,1):
        for x in grid((2,2,2)):
            points=[tuple((2*j+d+k)%4 for j,k in zip(x,b)) for b in CORNERS]
            masks.append(sum((v in offset)<<i for i,v in enumerate(points)))
    twist=[flags(m) for m in masks]
    basis=[]
    for j in range(len(labels)):
        col=[]
        for d in (0,1):
            for x in grid((2,2,2)):
                pts=[tuple((2*u+d+v)%4 for u,v in zip(x,b)) for b in CORNERS]
                col.append(sum(((rows[v]>>j)&1)<<i for i,v in enumerate(pts)))
        assert all(flags(m)==0 for m in col)
        basis.append(col)
    hist=Counter()
    for j in range(1<<len(labels)):
        if j:
            prev=basis[(j&-j).bit_length()-1]
            masks=[a^b for a,b in zip(masks,prev)]
        hist[tuple(sorted(kind[m] for m in masks))]+=1
    assert sum(hist.values())==65536
    val=[sum(a*3**(12-k) for k,a in enumerate(row)) for row in polys]
    numerator=sum(n*prod(val[i] for i in term) for term,n in hist.items())
    return dict(offset=sorted(offset),flags=twist,terms=len(hist),at_third_num=numerator,
                symbolic_types=[[list(k),v] for k,v in sorted(hist.items())])


if __name__=='__main__':
    z=sector(set())
    v=sector({(1,1,0),(2,1,0),(2,0,0),(1,0,0)})
    assert any(v['flags'])
    out=dict(local=polys,groups=structure(),sectors=[z,v])
    for row in out['sectors']:
        print(row['flags'],row['terms'],row['at_third_num'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,separators=(',',':'))+'\n')

