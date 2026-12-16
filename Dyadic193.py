"""Periodic dyadic cubes. Direct binary elimination on the bipartite graph.
Weights i^d are checked against a complete spin sum on small instances.
No real/complex floating point is used."""
from Grid193 import product,save

def solve(rows,rhs):
    tab={}; consistent=True
    for a,b in zip(rows,rhs,strict=True):
        while a:
            pivot=(a&-a).bit_length()-1
            if pivot not in tab:
                tab[pivot]=(a,b)
                break
            x,y=tab[pivot]
            a ^= x;b ^= y
        if not a and b:consistent=False
    if not consistent:return None,len(tab)
    v=0
    for i,(a,b) in sorted(tab.items(),reverse=True):
        v|=((b+(v&a).bit_count())&1)<<i
    return v,len(tab)

def sites(n,L):
    nodes=list(product(range(L),repeat=n))
    color=[[p for p in nodes if (sum(p)&1)==k] for k in (0,1)]
    ix=[{p:i for i,p in enumerate(C)} for C in color]
    B=[[] for i in (0,1)]
    for c in (0,1):
        for p in color[c]:
            mask=0
            for i in range(n):
                for s in (-1,1):
                    t=p[:i]+((p[i]+s)%L,)+p[i+1:]
                    mask^=1<<ix[c^1][t]
            B[c].append(mask)
    return color,ix,B

def gauss(n,L):
    color,ix,B=sites(n,L)
    m=L**n//2
    sol,r=solve(B[1],[n&1]*m);sol2,r2=solve(B[0],[n&1]*m)
    assert r==r2
    if sol is None or sol2 is None:return 0,r
    return (-1)**(n*sol.bit_count()) << (2*m-r),r

def direct(n,L):
    N=L**n;z=list(product(range(L),repeat=n))
    m={p:i for i,p in enumerate(z)}
    edge=[(i,m[p[:j]+((p[j]+1)%L,)+p[j+1:]]) for i,p in enumerate(z) for j in range(n)]
    a=[0,0,0,0]
    for x in range(0,1<<N,2):
        num=sum(((x>>i)^(x>>j))&1 for i,j in edge)
        a[num%4]+=2
    assert a[1]==a[3]==0
    return a[0]-a[2]

def build():
    assert __debug__
    tests={1:[4,8,16,32],2:[4,8,16,32,64],3:[4,8,16],4:[4,8],5:[4],6:[4]}
    logs=[]
    for n,Ls in tests.items():
        for L in Ls:
            z,r=gauss(n,L)
            m=L**n
            assert z==(-1)**(n*(m//4))*2**(m//2+L**(n-1))
            if m<=16:assert z==direct(n,L)
            logs.append([n,L,r,1 if z>0 else -1,abs(z).bit_length()-1])
    other=[]
    for L in (6,10,12,14,18,20):
        z,r=gauss(3,L)
        other.append([L,r,0 if not z else (1 if z>0 else -1),None if not z else abs(z).bit_length()-1])
    print('exact n,L,rank,sign,log2',logs,'other L',other)
    return dict(exact=logs,other=other)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    save('Dyadic193',build())
