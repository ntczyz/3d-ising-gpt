from fractions import Fraction as F
from PlanarTrial37 import geometry,value
def at(a=F(47,968)):
    q,t=F(1,2),F(1,3)
    es,match,_=geometry(3,4);n=12;m=len(match);E=len(es);v=(1+q)**n
    # Entry at spin s of D u is integer tab[s] / den.
    A,B=a.numerator,a.denominator; den=(2**E)*B**m
    tab=[]; num2=0
    for s in range(2**n):
        diff=[((s>>i)^(s>>j))&1 for i,j in es]
        h=sum(diff);d=sum(diff[i] for i in match)
        ds=2**(E-h); us=(B+A)**(m-d)*(B-A)**d
        tab.append(ds*us);num2+=ds*us*us
    for i in range(n):
        b=1<<i
        for j in range(0,2**n,2*b):
            for k in range(j,j+b):
                z,w=tab[k],tab[k+b];tab[k]=z+w;tab[k+b]=z-w
    z1=F(tab[0],den*2**n)
    z2=F(num2,den*2**n*B**m)
    R=value(3,4,q,a)
    mincor=R+v*(E-m)*t**4*z1**2/z2
    edgesum=sum(F(tab[(1<<i)|(1<<j)],den*2**n)**2 for k,(i,j) in enumerate(es) if k not in match)
    planar=R+v*t**2*edgesum/z2
    second=v*sum(t**s.bit_count()*h*h for s,h in enumerate(tab))/(den*2**n)**2/z2
    assert R<mincor<=planar<=second
    return R,mincor,planar,second
if __name__=='__main__':
    for v in at(): print(float(v))
