"""Exact integers for the first (111) triangular section with an interior spin."""
from collections import Counter
from fractions import Fraction as F

from Cap80 import cap,level,masks


def fwht(v):
    a=v.copy()
    for j in range((len(v)-1).bit_length()):
        m=1<<j
        for k in range(0,len(v),2*m):
            for i in range(k,k+m):
                x,y=a[i],a[i+m]
                a[i],a[i+m]=x+y,x-y
    return a


def push(h,v,a,b):
    """Matched-site gates; raw Boltzmann weights b+a (equal) and b-a (opposite)."""
    lo,hi=level(h),level(h+1)
    n=len(lo)
    parents=masks(lo,hi)
    piv=[hi.index((x+1,y,z)) for x,y,z in lo]
    extra=[i for i in range(len(hi)) if i not in piv]
    out=[0]*(1<<len(hi))
    plus,minus=b+a,b-a
    def weight(s,m,sy):
        d=m.bit_count(); k=(s&m).bit_count()
        if sy:k=d-k
        return plus**(d-k)*minus**k
    embed=[sum(((s>>i)&1)<<j for i,j in enumerate(piv)) for s in range(1<<n)]
    for y in range(1<<len(extra)):
        off=sum(((y>>i)&1)<<j for i,j in enumerate(extra))
        work=v.copy()
        for k,j in enumerate(extra):
            for s in range(len(v)):work[s]*=weight(s,parents[j],y>>k&1)
        for i,j in enumerate(piv):  # lower points are lexicographically ordered by x
            m=parents[j]^(1<<i)
            for s in range(len(v)):
                if s>>i&1:continue
                r=s^(1<<i)
                x,z=work[s],work[r]
                work[s]=(plus*x+minus*z)*weight(s,m,0)
                work[r]=(minus*x+plus*z)*weight(s,m,1)
        for s,x in enumerate(work):out[off|embed[s]]=x
    return out


def main():
    a,b=5,23
    t=F(a,b)
    den=[1]*8
    num=[(-1)**((s&3).bit_count()) for s in range(8)]
    for h in (1,2):
        den,num=push(h,den,a,b),push(h,num,a,b)
    center=1<<level(3).index((1,1,1))
    D=(den[0],den[center])
    N=(num[0],num[center])
    responses=[F(n,d) for n,d in zip(N,D)]
    print("clamped P3 responses",[(str(x),float(x)) for x in responses])
    rows=masks(level(3),level(4))
    side=sum(1<<i for i,r in enumerate(rows) if r.bit_count()==2)
    triple=sum(1<<i for i,r in enumerate(rows) if r.bit_count()==3)
    # Sum P5 first, independently at every vertex conditional on P4.
    top=masks(level(4),level(5))
    upper=[]
    for s in range(1<<15):
        u=1
        for m in top:
            k=(s&m).bit_count();d=m.bit_count()
            u*= (b+a)**(d-k)*(b-a)**k+(b-a)**(d-k)*(b+a)**k
        upper.append(u)
    freeden,freenum=push(3,den,a,b),push(3,num,a,b)
    # At P4 without P5 this is the independently checked height-four cap.
    assert F(sum(freenum),sum(freeden))==cap(4,(1-t)/(1+t))
    Z=sum(x*y for x,y in zip(freeden,upper))
    C=sum(x*y for x,y in zip(freenum,upper))
    tail=fwht(upper)
    mass=[0,0]
    counts=Counter()
    sector_values={}
    for B in range(1<<15):
        if B.bit_count()%2 or (B&side).bit_count()<8:continue
        w=[]
        for s in (0,center):
            v=1
            for j,m in enumerate(rows):
                k=(s&m).bit_count();d=m.bit_count()
                x=(b+a)**(d-k)*(b-a)**k
                y=(b-a)**(d-k)*(b+a)**k
                v*= (x-y if B>>j&1 else x+y)//2
            w.append(v)
        l=(B&triple).bit_count()
        ratio=((1-t*t)/(1+3*t*t))**(3-l)*((1-t*t)/(3+t*t))**l
        assert F(w[1],w[0])==ratio
        counts[l]+=1
        sector_values[l]=F(N[0]+ratio*N[1],D[0]+ratio*D[1])
        for j in range(2):mass[j]+=2*w[j]*tail[B]
    z=sum(x*y for x,y in zip(mass,D))
    c=sum(x*y for x,y in zip(mass,N))
    assert counts=={0:40,1:120,2:120,3:40}
    print("four readouts",[float(sector_values[i]) for i in range(4)])
    print("d5, restricted mass/Z, deletion error",float(F(C,Z)),float(F(z,Z)),
          float(F(C,Z)-F(C-c,Z-z)))


if __name__=="__main__":main()
