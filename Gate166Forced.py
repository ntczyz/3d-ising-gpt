from Axis166 import rank,grid
import json
from pathlib import Path
def labels(dims):
    m,n,p=dims
    xyz=tuple(2*a for a in dims)
    indexes={x:i for i,x in enumerate(grid(xyz))}
    for d in [0,1]:
        for x in grid(dims):
            h=[0]*4
            for bits in grid([2,2,2]):
                a=1<<indexes[tuple((2*u+d+b)%l for u,b,l in zip(x,bits,xyz))]
                h[0]|=a
                for i,b in enumerate(bits):
                    if b:h[i+1]|=a
            yield h

def trial(dims):
    m,n,p=dims
    rows=list(labels(dims))
    g=len(rows)
    dims3=rank(v for r in rows for v in r)
    d1=rank(v for a,b,c,d in rows for v in (a,b^c,b^d))
    return [dims,g,g+d1-dims3,dims3-d1,3*g-d1]
if __name__=="__main__":
    tests=[(i,i,i) for i in range(2,10)]+[(2,3,4),(3,4,5),(2,3,3),(3,3,7),(4,4,6),(5,6,7),(6,6,8)]
    rows=[trial(d) for d in tests]
    print(*rows,sep='\n')
    Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=2)+'\n')
