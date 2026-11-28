"""Spatial coefficients of inverse two-point function, constant term fixed at one."""
from collections import defaultdict
from itertools import permutations,product
from Cuts88 import plane_series


def kernel(order):
    origin=(0,0,0)
    g=[{} for _ in range(order+1)]
    g[0][origin]=1
    for x in range(1,order+1):
        offsets=[(y,z) for y in range(x+1) for z in range(y+1) if x+y+z<=order]
        for (y,z),values in plane_series(x,order-x,offsets).items():
            orbit={tuple(a*b for a,b in zip(v,w)) for v in permutations((x,y,z))
                   for w in product((-1,1),repeat=3)}
            for k,c in enumerate(values,x):
                if c:
                    g[k].update((p,c) for p in orbit)
    h=[{origin:1}]
    for n in range(1,order+1):
        row=defaultdict(int)
        for k in range(1,n+1):
            for (x,y,z),a in g[k].items():
                for (i,j,l),b in h[n-k].items():
                    row[x+i,y+j,z+l]-=a*b
        h.append({p:c for p,c in row.items() if c})
        print(n,{p:c for p,c in h[-1].items() if p[0]>=p[1]>=p[2]>=0},flush=True)
    return h


if __name__=='__main__':
    import sys
    kernel(int(sys.argv[1]) if len(sys.argv)>1 else 12)
