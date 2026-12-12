from Flip156 import corner
from collections import defaultdict
from itertools import product
import mpmath as mp
import sympy as sp


def charge(n,b):
    if n==0:
        return sp.Matrix([[b]])
    H=[]
    S=sp.eye(4**n)[:,::-1]
    for a in [1,-1,-1,1]:
        H.append(charge(n-1,a))
    z=sp.diag(*[b-a for a in (1,-1,-1,1) for _ in range(4**(n-1))])
    return sp.diag(*H)+z*S


def groups(n,W=2):
    labels=defaultdict(list)
    for bits in product(range(2),repeat=W*n):
        f=sum((i//W+1)*v for i,v in enumerate(bits))
        q=0 if W==1 else (-1)**sum(bits)+2*(sum(bits[1::2])-sum(bits[::2]))
        labels[q].append((f,bits))
    return {q: sorted(z) for q,z in labels.items()}


def energy(p,d,n,W=2):
    M,D,L=corner(W,n,p,d)
    A=M[0]
    Q=charge(n,1) if W==2 else sp.zeros(A.rows)
    assert Q*A==A*Q
    a=A.rows
    H=mp.matrix(a)
    for i in range(a):
        for j in range(a):
            H[i,j]=mp.sqrt(int(A[i,j]*A[j,i]))/L
    B=mp.matrix(Q.tolist())
    vals,P=mp.eigsy(H)
    diag=P.T*B*P
    en=defaultdict(list)
    for i in reversed(range(a)):
        q=int(mp.nint(diag[i,i]))
        assert abs(diag[i,i]-q)<mp.mpf('1e-30')
        en[q].append(mp.log(vals[i]))
    return dict(en)

def analyse(n,W,p=2,d=9):
    coding=groups(n,W)
    E=energy(p,d,n,W)
    # Independently estimate valuations at small t.
    a=energy(1,100,n,W)
    b=energy(1,200,n,W)
    values={}
    for q,z in coding.items():
        assert len(z)==len(E[q])
        powers=[int(mp.nint((u-v)/(2*mp.log(2)))) for u,v in zip(a[q],b[q])]
        assert powers==[g[0] for g in z]
        for (_,x),y in zip(z,E[q]):
            values[x]=y
    def transform(e):
        F=defaultdict(list)
        for h in e:
            k=sum(h)
            if k:
                k=k+1-k%2 if W==2 else k
                F[k].append(abs(mp.fsum((-1)**sum(i*j for i,j in zip(h,x))*y for x,y in e.items())/len(e)))
        return F
    coeff=transform(values)
    if W==1 and n==3:
        # The sole equal-valuation pair is ambiguous. Choose the orientation
        # preserving the free one-chain decomposition, and record it.
        x,y=(0,0,1),(1,1,0)
        values[x],values[y]=values[y],values[x]
        alt=transform(values)
        if max(alt[3])<max(coeff[3]):
            coeff=alt
            print("W=1 n=3 reversed the order-3 tie")
    print("W",W,"n",n,"charge sector distribution",{q:len(z) for q,z in sorted(coding.items())})
    for k,c in sorted(coeff.items()):
        count=sum(u>mp.mpf("1e-35") for u in c)
        print("  degree",k,"nonzero",count,"of",len(c),"min",mp.nstr(min(c),9),"max",mp.nstr(max(c),9))
        assert count==(len(c) if W==2 or k==1 else 0)


if __name__=="__main__":
    mp.mp.dps=100
    print("t=2/9, raw log M, excluding the two sector means")
    for w,n in product((1,2),(1,2,3)):
        analyse(n,w)

