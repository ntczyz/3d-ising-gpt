"""Radius renewal on height-space Taylor series, independent of angular integrals.
coefficient at height m equals [s^(m+2*i)] for 0<=i<=D-m.
This triangular range is invariant under both kernels L and K.
"""
from math import comb
from Angle189 import angle,physical
def fresh(D):
    return [[0]*(D-m+1) for m in range(D+1)]
def addto(t,r,a):
    for row,data in zip(t,r):
        for j,x in enumerate(data):row[j]+=a*x
def through(f,same):
    D=len(f)-1
    out=fresh(D)
    for m,row in enumerate(out):
        for j in range(int(same),D+1):
            def term(jump,delta,sign):
                z=0
                for i in range(min(len(f[j]),len(row)-jump)):
                    b=f[j][i]
                    row[i+jump]+=sign*((delta+1)*b+2*z)
                    z+=b
                # For columns j>=m, len(f[j]) + jump is len(row).
                # Otherwise len(f[j]) is already at least len(row).
            term(max(j-m,0),abs(j-m),1)
            if j:term(j,m+j,-1 if same else 1)
    return out
def full(R,D):
    base=fresh(D)
    for a in base:a[0]=1
    allF=[base]
    axis=[base]
    # powers[i] enters step r with K^(r-1-i) F_i.
    powers=[base]
    for r in range(1,R+1):
        f=fresh(D)
        for j,row in enumerate(powers):
            d=r-j
            first=4*comb(2*d-2,d-1)-comb(2*d,d)
            addto(f,row,first)
        allF.append(through(f,True))
        axis.append(through(axis[-1],True))
        if r<R:powers=[through(row,False) for row in powers]+[allF[-1]]
    return allF,axis
def summarize(R,D):
    A,B=full(R,D)
    return [[4*(a-b) for a,b in zip(f[1],g[1])] for f,g in zip(A,B)]
def test(N):
    tab=summarize(N,N+1)
    iso=[int(i==0)+sum(tab[r][i-r] for r in range(1,i+1)) for i in range(N+1)]
    assert iso==physical(N)
    for r in range(1,N+1):
        assert tab[r][0]==4*(4**r-comb(2*r,r)-1)
    return dict(triangle=[a[:N-i+1] for i,a in enumerate(tab)],isotropic=iso)

if __name__=='__main__':
    print(test(16)['isotropic'])
