"""Spin enumeration (integer Walsh transform) versus truncated connected correlations.
Python 3.10+, standard library. No floating point. All vertices have bit labels.
"""
from functools import cache
from math import comb

def box(n):
    # x,y,z -> 4*x+2*y+z. Add every transverse slice, then link it.
    edges=[]
    for x in range(n):
        i=x*4
        edges.extend((i+a,i+b) for a,b in [(0,1),(0,2),(1,3),(2,3)])
        if x:
            edges.extend((i+j-4,i+j) for j in range(4))
    return [(1<<a)|(1<<b) for a,b in edges]

def sub(a):
    s=a
    while s:
        yield s
        s=(s-1)&a
    yield 0

def indices(s):
    return tuple(i for i in range(s.bit_length()) if (s>>i)&1)

def integer_spin(v,g):
    """Compute 2^(-v) sum sigma_A prod (1+t sigma_i sigma_j) for all A."""
    n=len(g)
    def column(q):
        return [sum((-1)**i*comb(q,i)*comb(n-q,j-i)
                for i in range(max(0,j-n+q),min(q,j)+1)) for j in range(n+1)]
    pol=[column(q) for q in range(n+1)]
    h=[pol[sum((s&e).bit_count()==1 for e in g)] for s in range(1<<v)]
    for i in range(v):
        for s in range(1<<v):
            if (s>>i)&1:
                u=s^(1<<i)
                a,b=h[u],h[s]
                h[u],h[s]=[x+y for x,y in zip(a,b)],[x-y for x,y in zip(a,b)]
    den=1<<v
    assert all(c%den==0 and c>=0 for a in h for c in a)
    return [[c//den for c in a] for a in h]

def stream(v,g,r,keep,orders,ref,drop=True):
    # Pack normalized coefficients modulo 2^r; adjacent lanes cannot carry
    # into each other in any single reduced sum, difference or product.
    Q=1<<r
    d=2*r+(orders+1).bit_length()+2
    ones=sum(1<<(d*i) for i in range(orders+1))
    mask=(Q-1)*ones
    def subpol(a,b): return (a+ones*Q-b)&mask
    def shift(a): return (a<<d)&mask
    def times(a,b): return a*b&mask
    def pack(a): return sum((x%Q)<<(d*i) for i,x in enumerate(a))
    def inv(a):
        assert a%Q==1
        z=1
        for _ in range((orders+1).bit_length()):
            z=times(z,subpol(2,times(z,a)))
        assert times(z,a)==1
        return z
    def extend(data):
        @cache
        def proper(S):
            k=S&-S
            p=0
            for t in sub(S^k):
                B=t|k
                if B!=S and B.bit_count()%2==0 and B.bit_count()<=2*r:
                    p=(p+times(connected(B),read(S^B)))&mask
            return p
        @cache
        def connected(S):
            assert 0<S.bit_count()<=2*r
            return subpol(data[S],proper(S))
        @cache
        def read(S):
            return data[S] if S.bit_count()<=2*r else proper(S)
        return read
    Z=1
    U=0
    M={0:1}
    peak=0
    witness=None
    hits=0
    future=[keep]
    for e in g[::-1]:
        future.append(future[-1]|e)
    for j,e in enumerate(g):
        U|=e
        for s in sub(U):
            if s.bit_count()%2==0 and s.bit_count()<=2*r:
                M.setdefault(s,0)
        peak=max(peak,len(M))
        read=extend(M)
        D=1+shift(M[e])
        Z=times(Z,D)
        a=inv(D)
        N={}
        U&=future[-j-2] if drop else (1<<v)-1
        for s,z in M.items():
            if s&~U:
                continue
            val=shift(read(s^e))
            N[s]=times(a,(z+val)&mask)
            if (s^e).bit_count()>2*r and val:
                hits+=1
                delta=times(a,val)
                degree=((delta&-delta).bit_length()-1)//d
                if witness is None:
                    witness=(j+1,indices(e),indices(s),degree,(delta>>(degree*d))%Q)
        M=N
        assert M[0]==1
        if j in ref:
            a=ref[j]
            assert Z==pack(a[0]),(j,r,'vacuum')
            for s,z in M.items():
                assert times(Z,z)==pack(a[s]),(j,s,r)
    read=extend(M)
    last=ref[len(g)-1]
    all_even=0
    for s in sub(U):
        if s.bit_count()%2==0:
            assert times(Z,read(s))==pack(last[s]),(r,s)
            all_even+=1
    print(f'v={v} e={len(g)} bits={r} deg={orders} drop={drop} peak={peak} '
          f'final={len(M)}/{all_even} nonzeroTop={hits} firstLost={witness}')

def main():
    for n in (2,3):
        g=box(n)
        v=4*n
        reference={i:integer_spin(v,g[:i+1]) for i in range(len(g))}
        a=reference[len(g)-1]
        rank=len(g)-v+1
        assert all(sum(t)==(1<<rank) for s,t in enumerate(a) if s.bit_count()%2==0)
        print('cycle rank',rank,'max coefficient',max(map(max,a)),'vacuum',a[0])
        for r in (1,2,3):
            if n==2: stream(v,g,r,(1<<v)-1,len(g)+8,reference,False)
            stream(v,g,r,15<<(v-4),len(g)+8,reference)
        # All digits available at r=rank+1, even for the worst collisions.
        stream(v,g,rank+1,15<<(v-4),len(g)+8,reference)
    print('All comparisons passed. firstLost=(step,edge,retained,degree,increment mod 2^r).')
if __name__=='__main__':
    main()
