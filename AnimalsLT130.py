"""Translation classes of site sets; rooted nearest-neighbor increments with plus exterior."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt

def norm(points):
    mins=tuple(map(min,zip(*points)))
    return tuple(sorted((x-mins[0],y-mins[1],z-mins[2]) for x,y,z in points))

def adjacent(p):
    x,y,z=p
    return ((x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1))

def projections(s):
    return 2*(len({(x,y) for x,y,z in s})+len({(x,z) for x,y,z in s})+len({(y,z) for x,y,z in s}))

def perimeter(t):
    return sum(1 for p in t for q in adjacent(p) if q not in t)

def run(order):
    origin=((0,0,0),)
    current={origin}
    increments={}
    answer=[0]*(order+1)
    counts=[]
    while current:
        following=set()
        used=0
        for s in current:
            ss=set(s)
            if perimeter(ss)<=order:
                den=Counter(); num=Counter(); sub=Counter()
                used+=1
                for n in range(len(s)+1):
                    for pts in combinations(s,n):
                        t=set(pts)
                        k=perimeter(t)
                        if k<=order:
                            den[k]+=1
                            num[k]+=2*sum(1 for x,y,z in pts for h in (-1,1) if (x+h,y,z) not in t)
                        if pts and n<len(s):
                            key=norm(pts)
                            if key in increments: sub[key]+=1
                coeff=[0]*(order+1)
                for k in range(order+1):
                    coeff[k]=num[k]-sum(a*coeff[k-j] for j,a in den.items() if 0<j<=k)
                for key,h in sub.items():
                    for j,a in enumerate(increments[key]): coeff[j]-=h*a
                assert not any(coeff[:perimeter(ss)])
                increments[s]=coeff
                answer=[a+b for a,b in zip(answer,coeff)]
            for p in set(q for v in s for q in adjacent(v))-ss:
                candidate=norm(s+(p,))
                if projections(candidate)<=order: following.add(candidate)
        counts.append(used)
        current=following
    return counts, {k:v for k,v in enumerate(answer) if v}

if __name__=="__main__":
    import sys
    print(run(int(sys.argv[1]) if len(sys.argv)>1 else 24))
