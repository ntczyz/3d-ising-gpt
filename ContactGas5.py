"""Bow-tie even animals and exact finite-difference sets for short conflicts."""
from itertools import combinations
from math import cosh,exp,log,log1p,tanh
from PolygonGas4 import steps

zero=(0,0,0)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def square(a,b):
    return frozenset((zero,a,b,add(a,b)))
faces=[square(a,b) for a,b in combinations(steps,2) if sum(x*y for x,y in zip(a,b))==0]
bow=[p|q for p,q in combinations(faces,2) if len(p&q)==1]
# A bow-tie has a unique degree-four vertex. Some seven-vertex supports
# could in principle coincide for different decorations; retain the list.
assert len(bow)==30

def short_polygons(L):
    # Lexicographically first vertex is the root, first neighbor < last.
    lists={k:[] for k in range(4,L+1,2)}
    def dfs(path,used):
        v=path[-1]
        for d in steps:
            w=add(v,d)
            if w==zero:
                if len(path)>=4 and path[1]<path[-1]:
                    lists[len(path)].append(frozenset(used))
            elif w>zero and w not in used and len(path)<L and sum(map(abs,w))<=L-len(path):
                dfs(path+[w],used|{w})
    dfs([zero],{zero})
    return lists
def offsets(p,q):
    return len({sub(a,b) for a in p for b in q})

if __name__=="__main__":
    K=.221654626
    t=tanh(K)
    ns={4:3,6:22,8:207,10:2412,12:31754,14:452640}
    base=log(2)+3*log(cosh(K))
    for k,m in ns.items():
        H=sum((2*k*j*n/3)*(.5 if j==k else 1)*log1p(t**j) for j,n in ns.items() if j<=k)
        base+=m*log1p(t**k*exp(-H))
    small=short_polygons(8)
    assert all(len(qs)==ns[k] for k,qs in small.items())
    for weight in (1,1/3):
        z=weight*t**8
        h=sum((13*j*n/3+2*(j==4))*log1p(t**j) for j,n in ns.items())
        refined=30*log1p(z*exp(-h-869/2*log1p(z)))
        gain=0
        for p in bow:
            hp=0
            for j,n in ns.items():
                bound=13*j*n//3+2*(j==4)
                count=sum(offsets(p,q) for q in small[j]) if j in small else bound
                assert count<=bound
                hp+=count*log1p(t**j)
            own=sum(offsets(p,q) for q in bow)-1
            assert own<=869
            gain+=log1p(z*exp(-hp-own/2*log1p(z)))
        print(weight,"simple-loop base",base,"cycle-rank bound",base+refined,
              "exact short-conflict bound",base+gain)
