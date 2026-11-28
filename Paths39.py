"""Enumerate disjoint diagonal paths from an end plaquette, by total length."""
def paths(start,end,excluded,cap,width,depth):
    def dfs(p,used,remaining):
        if p==end:
            yield frozenset(used),cap-remaining
            return
        if sum(abs(a-b) for a,b in zip(p,end))>remaining:
            return
        for ax,limit in enumerate((2,width,depth)):
            for delta in (-1,1):
                q=list(p)
                q[ax]+=delta
                q=tuple(q)
                if 0<=q[ax]<limit and q not in used and q not in excluded:
                    yield from dfs(q,used|{q},remaining-1)
    yield from dfs(start,{start},cap)

def leading(width,depth,col,cap):
    a,b,c,d=(0,col,0),(0,col+1,0),(1,col+1,0),(1,col,0)
    pool=list(paths(a,c,{b,d},cap-4,width,depth))
    counts={}
    for support,k in pool:
        for _,j in paths(b,d,support,cap-k,width,depth):
            counts[k+j]=counts.get(k+j,0)+1
    return sorted(counts.items())

if __name__=='__main__':
    for w in range(2,11):
        print(w,[leading(w,6,j,12) for j in range((w+0)//2)])

