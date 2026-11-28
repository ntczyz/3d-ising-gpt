"""Exact field-ratio elimination on physical boxes, independently checked by spin sums."""
from fractions import Fraction as F
from itertools import product


def odds(v, live, shifts, neighbors, a):
    # a=exp(2K). The external field at i is K*shifts[i].
    children=sorted(live.intersection(neighbors[v]))
    ans=a**shifts[v]
    for j,w in enumerate(children):
        cur=shifts.copy()
        for k,q in enumerate(children):
            cur[q]+=(k<j)-(k>j)
        z=odds(w,live-{v},cur,neighbors,a)
        ans*=(a*z+1)/(z+a)
    return ans


def check(dims):
    sites=list(product(*(range(d) for d in dims)))
    adj=[{j for j,y in enumerate(sites) if sum(abs(a-b) for a,b in zip(x,y))==1}
         for x in sites]
    edges=[(i,j) for i,r in enumerate(adj) for j in r if i<j]
    a=F(14,9)
    v=len(sites)-1
    def conditional():
        fields=[int(i in adj[0]) for i in range(len(sites))]
        z=odds(v,set(range(1,len(sites))),fields,adj,a)
        return (z-1)/(z+1)
    den=num=0
    for s in range(1<<len(sites)):
        cuts=sum(((s>>i)^(s>>j))&1 for i,j in edges)
        mass=9**cuts*14**(len(edges)-cuts)
        den+=mass
        num+=mass*(-1)**((s^(s>>v))&1)
    assert conditional()==F(num,den)
    print("opposite corners",dims,F(num,den))


if __name__=="__main__":
    check((2,2,2))
    check((2,2,3))
