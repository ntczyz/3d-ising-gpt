"""Compare true connected slab jets with the two longest-span source shells."""
from fractions import Fraction as F
from math import comb
from Collective70 import plane

def summed(r,c,a,b):
    import sympy as sp
    ws=plane(r,c,a,b); z=sum(ws); states=range(len(ws))
    corr=[sp.Rational(sum(w*(-1)**((s&i).bit_count()) for s,w in enumerate(ws)),z)
          for i in states]
    p=[s for s in states if s.bit_count()==2]
    q=[s for s in states if s.bit_count()==4]
    v,w=(sp.Matrix([corr[s] for s in group]) for group in (p,q))
    def cov(dst,src):
        return sp.Matrix([[corr[i^j]-corr[i]*corr[j] for j in src] for i in dst])
    x=sp.Rational(b-a,b+a)**2
    y=(sp.eye(len(p))-x*cov(p,p)).inv()*v
    s=v.dot(v)
    first=x*v.dot(y)
    dressed=w+x*cov(q,p)*y
    second=x*(x*dressed.dot(dressed)-(first-x*s)**2/x-
              s*x*(y.dot(y)-s)-x*s*s/2)
    print('summed',r,c,'q',a,b,float(first),float(second),float(first+second))

def check(r,c,maxd):
    n=r*c; ws=plane(r,c); z=sum(ws); states=range(1<<n)
    corr=[F(sum(w*(-1)**((a&s).bit_count()) for s,w in enumerate(ws)),z)
          for a in states]
    P=[a for a in states if a.bit_count()==2]
    B=[a for a in states if a.bit_count()==4]
    def inner(a,b):
        return sum(x*y for x,y in zip(a,b))
    def apply(dst,src,vec):
        return [sum((corr[a^b]-corr[a]*corr[b])*v for b,v in zip(src,vec)) for a in dst]
    v=[corr[a] for a in P]; w=[corr[a] for a in B]
    p=[v]; b=[]
    for _ in range(maxd):
        b.append(apply(B,P,p[-1]))
        p.append(apply(P,P,p[-1]))
    f=[F(0)]+[inner(v,h) for h in p]
    def row(d):
        if d==1:
            return inner(w,w)-f[1]**2/2
        single=2*inner(w,b[d-2])+sum(inner(b[j],b[d-3-j]) for j in range(d-2))
        return single-d*f[1]*f[d]-sum(f[a]*f[d+1-a] for a in range(2,d))
    # Independent calculation standard spin transfer with open vertical ends.
    order=2*(maxd+1)
    step=[[sum((-1)**j*comb(h,j)*comb(n-h,k-j) for j in range(k+1)
               if j<=h and k-j<=n-h) for k in range(min(n,order)+1)] for h in range(n+1)]
    logs=[[0]*(maxd+2) for _ in range(2)]
    vec=[[w0]+[0]*order for w0 in ws]
    for d in range(1,maxd+1):
        out=[]
        for s in states:
            vnew=[0]*(order+1)
            for t in states:
                co=step[(s^t).bit_count()]
                for j,bj in enumerate(co):
                    for k in range(order+1-j):
                        vnew[k+j]+=bj*vec[t][k]
            out.append([ws[s]*a for a in vnew])
        vec=out
        jet=[F(sum(row[2*k] for row in vec),z**(d+1)) for k in range(maxd+2)]
        log=[F(0)]
        for k in range(1,maxd+2):
            log.append(jet[k]-sum((i*log[i]*jet[k-i] for i in range(1,k)),F(0))/k)
        logs.append(log)
        delta=[a-2*b0+c0 for a,b0,c0 in zip(*logs[-1:-4:-1])]
        assert delta[:d]==[0]*d and delta[d]==f[d] and delta[d+1]==row(d)
        print((r,c),d,float(f[d]),float(row(d)))

if __name__=='__main__':
    check(2,2,6)
    check(2,3,5)
    summed(2,3,9,14)
