"""Exact integer open-box check; occupied bond weights 2 and 1."""
from itertools import product
from math import isqrt, prod

def prefix(j):
    if j==0:
        return 0
    return (isqrt(2*j*j) if j>0 else -isqrt(2*j*j)-1)-j

def hidden(p, F):
    x,y,z=p
    n=x+y+z
    j=(n-1)//2
    anchor=j+2*F(j)
    if n%2:
        return (x+2*y-anchor)%3==0
    v=2*(F(j+1)-F(j))
    return (x+2*y-anchor-1)%3 in (0,(v-1)%3)

sites=list(product(range(3),range(2),range(2)))
edges=[(i,j) for i,p in enumerate(sites) for j,q in enumerate(sites[:i])
        if sum(abs(a-b) for a,b in zip(p,q))==1]
def full():
    return sum(2**sum(s[i]==s[j] for i,j in edges)
               for s in product((0,1),repeat=len(sites)))
def fold(F):
    even=[i for i,p in enumerate(sites) if hidden(p,F) and sum(p)%2==0]
    adj={i:[(y if x==i else x) for x,y in edges if i in (x,y)] for i in even}
    other=[i for i,p in enumerate(sites) if i not in even]
    rem=[(i,j) for i,j in edges if i not in even and j not in even]
    z=0
    for r in product((0,1), repeat=len(other)):
        s=dict(zip(other,r))
        w=2**sum(s[i]==s[j] for i,j in rem)
        for i in even:
            w*=sum(2**sum(u==s[j] for j in adj[i]) for u in (0,1))
        z+=w
    return len(even),z

def chain_fold(F):
    mid={i for i,p in enumerate(sites) if hidden(p,F) and sum(p)%2==0}
    anchor={i for i,p in enumerate(sites) if hidden(p,F) and sum(p)%2}
    ext=sorted(set(range(len(sites)))-mid-anchor)
    neigh={i:{b if a==i else a for a,b in edges if i in (a,b)}
           for i in range(len(sites))}
    z=0
    for r in product((0,1),repeat=len(ext)):
        s=dict(zip(ext,r))
        factor=2**sum(s[a]==s[b] for a,b in edges if a in s and b in s)
        unary={a:[2**sum(s[i]==v for i in neigh[a] if i in s) for v in (0,1)]
               for a in anchor}
        link={}
        for i in mid:
            ends=sorted(neigh[i]&anchor,key=lambda a:sum(sites[a]))
            assert len(ends)<=2 and not (neigh[i]&mid)
            def tab(config):
                seen=[s[j] for j in neigh[i] if j in s]+list(config)
                return sum(2**seen.count(v) for v in (0,1))
            if not ends:
                factor*=tab(())
            elif len(ends)==1:
                for a in (0,1):
                    unary[ends[0]][a]*=tab((a,))
            else:
                u,v=ends
                assert sum(sites[v])-sum(sites[u])==2
                table=link.setdefault((u,v),[[1,1],[1,1]])
                for a,b in product((0,1),repeat=2):
                    table[a][b]*=tab((a,b))
        succ={a:b for a,b in link}
        assert len(succ)==len(link)==len(set(succ.values()))
        for a in anchor-set(succ.values()):
            vec=unary[a][:]
            while a in succ:
                b=succ[a]
                vec=[unary[b][v]*sum(vec[u]*link[a,b][u][v] for u in (0,1))
                     for v in (0,1)]
                a=b
            factor*=sum(vec)
        z+=factor
    return z

if __name__=='__main__':
    exact=full()
    for name,F in [('mechanical',prefix),('always-y',lambda j:j),('always-z',lambda j:0)]:
        mid,z=fold(F)
        assert chain_fold(F)==z==exact
        print(name,'middle sites',mid,'exact Z times constant',z)
