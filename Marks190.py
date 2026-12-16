"""Independent one-edge deletion histories. Check that a walk plus two
subsets of its repeated positions suffices to recover a history, and that
terms involving no simple path to the attained radius cancel monomial by monomial.
"""
from math import comb
from functools import cache
from collections import defaultdict
from pathlib import Path
from Rib190 import ball
from CheckOrbit190 import save
import json

def marked(n,R,L):
    adj,rank=ball(n,R)
    bit={};edges=[]
    for a,row in enumerate(adj):
        for b in row:
            if a<b:
                bit[a,b]=bit[b,a]=1<<len(edges)
                edges.append((a,b))
    full=(1<<len(edges))-1
    @cache
    def gen(G,x,y,l):
        if x==y:return (((x,),0,0),) if l==0 else ()
        if not l:return ()
        # If a branch is too far away, no history of this length exists.
        if abs(rank[x]-rank[y])>l:return ()
        z=next((i for i in adj[x] if G&bit[x,i]),None)
        if z is None:return ()
        H=G^bit[x,z]
        out=list(gen(H,x,y,l))
        for path,a,b in gen(H,z,y,l-1):
            out.append(((x,)+path,2*a,2*b))
        for k in range(4,l,2):
            for c,u,v in gen(H,z,x,k-1):
                for f,g,h in gen(G,x,y,l-k):
                    assert not (u&(1<<(k-1)) or v&(1<<(k-1)) or h&1)
                    out.append(((x,)+c+f[1:],1+2*u+(g<<k),2*v+(1<<k)+(h<<k)))
        return tuple(out)
    def decode(G,y,path,start,stop):
        x=path[0]
        if x==y:
            assert len(path)==1 and start==stop==0
            return
        z=next(i for i in adj[x] if G&bit[x,i])
        H=G^bit[x,z]
        if path[1]!=z:
            decode(H,y,path,start,stop)
        elif not start&1:
            assert not stop&1
            decode(H,y,path[1:],start>>1,stop>>1)
        else:
            depth=1
            for k in range(1,len(path)):
                if stop>>k&1:
                    depth-=1
                    if depth==0:break
                depth+=(start>>k)&1
            assert depth==0 and path[k]==x
            decode(H,x,path[1:k+1],(start% (1<<k))>>1,(stop% (1<<k))>>1)
            decode(G,y,path[k:],start>>k,(stop>>k)^1)
    memo={}
    def essential(G):
        if G in memo:return memo[G]
        def go(x,seen,rad):
            if x==1:return rad
            return max((go(z,seen|{z},max(rad,rank[z])) for z in adj[x]
                        if z not in seen and G&bit[x,z]),default=-1)
        memo[G]=go(0,{0},0)
        return memo[G]
    table={}
    for l in range(1,L+1,2):
        words=gen(full,0,1,l)
        assert len(set(words))==len(words)
        coeff=defaultdict(int);counts=defaultdict(int)
        for path,a,b in words:
            assert a.bit_count()==b.bit_count()
            for i,v in enumerate(path):
                if a>>i&1:assert v in path[i+1:]
                if b>>i&1:assert v in path[:i]
            counts[path]+=1
            decode(full,1,path,a,b)
            mon=tuple(sorted(bit[x,y] for x,y in zip(path,path[1:])))
            coeff[mon]+=(-1)**a.bit_count()
        dead=0
        levels=[0]*(R+1)
        for mon,v in coeff.items():
            S=sum(set(mon))
            r=max(rank[w] for j in set(mon) for w in edges[j.bit_length()-1])
            if essential(S)<r:
                assert not v
                dead+=1
            levels[r]+=v
        for path,k in counts.items():
            m=len(path)-len(set(path))
            assert k<=4**m
        for r in range(1,R+1):
            h=(l-2*r-1)//2
            if h<0:assert not levels[r]
            else:assert abs(levels[r])<=2**n*(h+1)*comb(l,h)*n**l*16**h
        print(n,R,l,len(words),len(set(counts)),dead,levels,flush=True)
        table[l]=dict(histories=len(words),walks=len(counts),discarded_supports=dead,
                      multiple=sum(k>1 for k in counts.values()),levels=levels)
        gen.cache_clear()
    return table
def test():
    old=json.loads(Path('BallSpinLong190.json').read_bytes())
    rows={}
    for n,R,L in [(2,3,11),(3,3,9)]:
        z=marked(n,R,L)
        for l,row in z.items():
            i=(l-1)//2
            for j in range(R+1):
                assert sum(row['levels'][:j+1])==old[str(n)][j][i]
        rows[n]=z
    save('Marks',rows)
if __name__=='__main__':test()
