"""Switch on precisely one ring of vertical columns over complete planar layers.
Independent finite planar spin expansion, height transfer and angular moments.
"""
from math import comb
from fractions import Fraction as Fr
from Angle189 import moment
from Height189 import through,addto,fresh
from Physical189 import compute
from Build189 import save

def leading(r):
    return 4*(comb(2*r,r)-1)
def horizontal(r):
    return 8*((r+3)*comb(2*r,r-1)-r*(r+1))
def longitudinal(r):
    b=comb(2*r,r)
    z=(2*r+1)*(2*r-6)*b
    assert z%3==0
    return 4*(r*(2*r-1)*(b-1)+z//3+2*4**r)
def walks(r):
    v=0
    for a in range(r+1):
        b=r-a
        p=comb(r,a)
        q=(b+1)*comb(r,a+1)+(a+1)*comb(r,b+1)
        v+=(4 if a*b else 2)*p*q
    return 2*v

def grid(R):
    tables=[]
    n=2*R+1
    for r in range(R+1):
        row=compute(R,n,active=r)
        terms=[[sum(v for k,v in row.items() if k[0]==2*j+1 and sum(k)==2*i+1)
               for j in range(i+1)] for i in range(R+1)]
        assert terms[0]==[1]
        tables.append(terms)
    layers=[]
    for r in range(1,R+1):
        diff=[[v-w for v,w in zip(a,b)] for a,b in zip(tables[r],tables[r-1])]
        assert not any(any(a) for a in diff[:r])
        assert diff[r]==[leading(r)]+[0]*r
        if r<R:
            assert diff[r+1]==[horizontal(r),longitudinal(r)]+[0]*r
        layers.append(diff)
    return dict(splits=layers,values=[[sum(t) for t in a] for a in tables])

def height(N,d):
    p=fresh(d+1)
    for a in p[1:]:a[0]=1
    ax=p
    result=[]
    powers=[p]
    for r in range(1,N+1):
        b=fresh(d+1)
        for i,a in enumerate(powers):
            h=r-i
            addto(b,a,4*comb(2*h-2,h-1)-comb(2*h,h))
        f=through(b,True)
        ax=through(ax,True)
        result.append([4*(v-w) for v,w in zip(f[1],ax[1])])
        powers=[through(a,False) for a in powers]+[f]
    return result

def add(a,b,s=1):
    return [v+s*w for v,w in zip(a,b)]
def mul(a,b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(len(a))]
def angular(N,d,axis=False):
    M={j:[] for j in (-1,0,1,2)}
    for r in range(N+1):
        for j in M:
            m=2*r+j
            v=moment(m,d+1) if m>=0 else [1]+[2]*(d+1)
            M[j].append(v if axis else [a*comb(2*r,r) for a in v])
    D=[M[1][0]]
    u=[M[1][0]]
    out=[]
    for r in range(1,N+1):
        drow=[0]*(d+2)
        nrow=[0]*(d+2)
        for i in range(r+1):
            drow=add(drow,mul(M[1][i],M[1][r-i]))
            nrow=add(nrow,mul(M[0][i],M[1][r-i]))
            if i:
                drow=add(drow,mul(M[0][i],M[2][r-i]),-1)
                nrow=add(nrow,mul(M[-1][i],M[2][r-i]),-1)
        D.append(drow)
        for i in range(1,r+1):
            nrow=add(nrow,mul(D[i],u[r-i]),-1)
        u.append(nrow)
        assert nrow[0]==0 and all(k%2==0 for k in nrow)
        out.append([(v-w)//2 for v,w in zip(nrow,nrow[1:])])
    return out

def legendre(N,s,axis=False):
    c=(1+s*s)/(1-s*s)
    P=[Fr(1),c]
    for j in range(1,2*N+1):
        P.append(((2*j+1)*c*P[-1]-j*P[-2])/(j+1))
    def term(j,r):
        n=2*r+j
        return P[n-1 if n>0 else -n]*(1 if axis else comb(2*r,r))
    D=[Fr(1)]
    a=[Fr(1)]
    for r in range(1,N+1):
        D.append(sum(term(1,i)*term(1,r-i) for i in range(r+1))
                   -sum(term(0,i)*term(2,r-i) for i in range(1,r+1)))
        n=sum(term(0,i)*term(1,r-i) for i in range(r+1))-sum(
            term(-1,i)*term(2,r-i) for i in range(1,r+1))
        a.append(n-sum(D[i]*a[r-i] for i in range(1,r+1)))
        if axis:
            assert a[r]==(P[2*r-2]-P[2*r])/(4*r-1)
    return [-(1-s*s)*v/(2*s) for v in a[1:]]

def test():
    N,d=18,38
    A=angular(N,d)
    B=angular(N,d,True)
    h=height(N,d)
    assert h==[[4*(v-w) for v,w in zip(a,b)] for a,b in zip(A,B)]
    nums=[]
    for i,row in enumerate(h):
        r=i+1
        assert row[:2]==[leading(r),longitudinal(r)]
        v=mul(row,[(-1)**j*comb(2*r-1,j) for j in range(d+1)])
        assert not any(v[2*r-1:])
        nums.append(v[:2*r-1])
    for r in range(1,121):
        assert horizontal(r)==walks(r)
    tests={}
    for s in [Fr(1,7),Fr(109,500),Fr(1,2),Fr(-3,4)]:
        C=legendre(N,s)
        D=legendre(N,s,True)
        for r,(v,w) in enumerate(zip(C,D),1):
            y=s*s
            assert 4*(v-w)==s*sum(k*y**j for j,k in enumerate(nums[r-1]))/(1-y)**(2*r-1)
        tests[str(s)]=[str(4*(v-w)) for v,w in zip(C,D)]
    print('moments vs heights',N*(d+1),'fixed-s checks',N*len(tests),flush=True)
    g=grid(4)
    print(g['values'],flush=True)
    save('Front',dict(grid=g,checks=N*(d+1),numerators=nums,values=tests))

if __name__=='__main__':
    test()
