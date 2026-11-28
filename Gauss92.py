"""Exact partition and arbitrary source sums at K=i*pi/4 on even cubic tori."""
from itertools import product
from math import prod


def cubic(dims):
    sites=list(product(*(range(d) for d in dims)))
    n=len(sites)
    ids={s:j for j,s in enumerate(sites)}
    edges=[]
    for i,s in enumerate(sites):
        for a,d in enumerate(dims):
            q=list(s)
            q[a]=(q[a]+1)%d
            edges.append((i,ids[tuple(q)]))
    black=[i for i,s in enumerate(sites) if sum(s)%2==0]
    white=sorted(set(range(n))-set(black))
    ib={i:j for j,i in enumerate(black)}
    iw={i:j for j,i in enumerate(white)}
    rows=[0]*len(black)
    for i,j in edges:
        if i not in ib: i,j=j,i
        rows[ib[i]]^=1<<iw[j]
    return sites,edges,black,white,rows


def basis(rows):
    piv={}
    for i,row in enumerate(rows):
        v,coeff=row,1<<i
        while v and v.bit_length() in piv:
            w,c=piv[v.bit_length()]
            v,coeff=v^w,coeff^c
        if v: piv[v.bit_length()]=(v,coeff)
    return piv


def solve(piv,value):
    coeff=0
    while value:
        pair=piv.get(value.bit_length())
        if pair is None: return None
        row,c=pair
        value,coeff=value^row,coeff^c
    return coeff


def source_summer(rows):
    m=len(rows)
    cols=[0]*m
    for i,r in enumerate(rows):
        while r:
            bit=r&-r
            cols[bit.bit_length()-1]|=1<<i
            r^=bit
    fwd,back=basis(rows),basis(cols)
    ones=(1<<m)-1
    def total(p=0,q=0):
        x=solve(fwd,ones^q)
        if x is None or solve(back,ones^p) is None: return 0
        sign=(-1)**(((ones^p)&x).bit_count()%2)
        return sign*(1<<(2*m-len(fwd)))
    return len(fwd),total


def direct(dims):
    sites,edges,*_=cubic(dims)
    total=0
    for mask in range(1<<len(sites)):
        cut=sum(((mask>>i)^(mask>>j))&1 for i,j in edges)
        assert cut%2==0
        total+=(-1)**(cut//2)
    return total


if __name__=='__main__':
    for dims in [(2,2,2),(2,2,4),(4,4,4),(6,6,6),(8,8,8),(10,10,10),
                 (12,12,12),(16,16,16),(4,6,8)]:
        sites,edges,black,white,rows=cubic(dims)
        rank,z=source_summer(rows)
        n=prod(dims)
        value=z()
        assert value==((1<<(n-rank)) if any(d%4==0 for d in dims) else 0)
        if n<=16: assert direct(dims)==value
        if len(set(dims))==1 and dims[0] in (4,8,16):
            assert n-rank==n//2+dims[0]**2
            assert all(z(1|(1<<j),0)==0 for j in range(1,len(black)))
            assert z(0,rows[0])==-value
            L=dims[0]
            for radius in (2,4):
                if 2*radius>=L: continue
                shell=[sites.index(tuple((radius*sign if a==j else 0)%L for j in range(3)))
                       for a in range(3) for sign in (-1,1)]
                # All proper nonempty subsets must have zero spin sum.
                for mask in range(1,64):
                    p=sum(1<<black.index(i) for j,i in enumerate(shell) if mask>>j&1)
                    assert z(p,0)==(value if mask==63 else 0)
        print(dims,rank,('0' if value==0 else f'2^{n-rank}'),flush=True)
