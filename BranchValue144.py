"""Certified finite time-index projection of the all-embeddings train observable."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path
import json

from flint import arb, arb_mat, ctx, fmpq


T=F(109,500)


def ball(x):
    f=F(x)
    return arb(fmpq(f.numerator,f.denominator))


def rational_endpoint(a):
    m,e=a.man_exp()
    return F(int(m))*F(2)**int(e)


def enclosure(a, digits=45):
    ten=10**digits
    low=rational_endpoint(a.lower())*ten
    high=rational_endpoint(a.upper())*ten
    return {"scale":digits,"lo":str(low.numerator//low.denominator),
            "hi":str(-((-high.numerator)//high.denominator))}


def eye(n):
    return arb_mat([[int(i==j) for j in range(n)] for i in range(n)])


def mball(a):
    return arb_mat([[ball(x) for x in row] for row in a])


def collatz(a, steps=160):
    """Outward exact Perron bounds before any ball operation."""
    size=len(a)
    scale=lcm(*(x.denominator for row in a for x in row))
    nums=[[int(x*scale) for x in row] for row in a]
    v=[1]*size
    for _ in range(steps):
        v=[sum(x*y for x,y in zip(row,v)) for row in nums]
        div=gcd(*v)
        v=[x//div for x in v]
    ratios=[F(sum(x*y for x,y in zip(row,v)),scale*z) for row,z in zip(nums,v)]
    lo,hi=min(ratios),max(ratios)
    assert hi-lo<F(1,10**90)
    mid,rad=(lo+hi)/2,(hi-lo)/2
    return arb(fmpq(mid.numerator,mid.denominator),fmpq(rad.numerator,rad.denominator))


def perron(e,metric):
    n=len(e)
    root=collatz(e)
    m=eye(n)*root-mball(e)
    cof=[arb(1)] if n==1 else [
        (-1)**i*arb_mat([[m[x,y] for y in range(n) if y!=i] for x in range(1,n)]).det()
        for i in range(n)]
    r=arb_mat([[x/cof[0]] for x in cof])
    assert all(x>0 for x in r.entries())
    l=arb_mat([[r[i,0]*ball(g) for i,g in enumerate(metric)]])
    l=l/(l*r)[0,0]
    return root,r,l


def spin_layer(p):
    states=list(product((1,-1),repeat=p+1))
    def angular(s):return prod((1+T*s[0]*v for v in s[1:]),start=F(1))
    metric=[angular(v) for v in states]
    a=[[h*prod(1+T*x*y for x,y in zip(s,v))/len(states) for v,h in zip(states,metric)]
       for s in states]
    return states,metric,a


def compressed(p):
    states,metric,a=spin_layer(p)
    e=[];o=[];g=[]
    for k in range(p+1):
        i=states.index(tuple([1]+[-1]*k+[1]*(p-k)))
        even=[F(0) for n in range(p+1)]
        odd=even.copy()
        for w,s in zip(a[i],states):
            j=sum(x!=s[0] for x in s[1:])
            even[j]+=w
            odd[j]+=s[0]*w
        e.append(even);o.append(odd)
        from math import comb
        g.append(metric[i]*comb(p,k))
    root,r,l=perron(e,g)
    return mball(e)/root,mball(o)/root,r,l


def powers(a,n):
    result=[eye(a.nrows())]
    for _ in range(n):result.append(result[-1]*a)
    return result


def center_block(p,size):
    even,odd,r,l=compressed(p)
    ep=powers(even,size)
    op=powers(odd,size)
    left=[l*z for z in op]
    right=[z*r for z in op]
    gs=[(l*x)[0,0] for x in right]
    # middle[b][a] stores the row after an odd gap a and an even gap b.
    middle=[[v*w for v in left] for w in ep]
    projection=r*l
    conn=(eye(even.nrows())-even+projection).inv()-projection
    sep=[v*conn for v in left]
    k=arb_mat(size,size)
    for n in range(1,size+1):
        for m in range(1,n+1):
            overlap=sum((middle[m][d]*right[n-m-d])[0,0] for d in range(n-m+1))
            overlap+=2*sum((middle[b][n-b]*right[m-b])[0,0] for b in range(1,m))
            gap=(sep[n]*right[m]+sep[m]*right[n])[0,0]
            value=overlap+gap-(n+m-1)*gs[n]*gs[m]
            k[n-1,m-1]=k[m-1,n-1]=value
    return gs[1:],k


def direct_coordinates(p,pairs):
    """Independent unsymmetrised full spin transfer and all overlapping displacements."""
    states,metric,a=spin_layer(p)
    rho,r,l=perron(a,metric)
    a=mball(a)/rho
    u=arb_mat([[s[0] if i==j else 0 for j in range(len(states))] for i,s in enumerate(states)])
    largest=max(max(x) for x in pairs)
    pw=powers(a,largest)
    g=[(l*u*z*u*r)[0,0] for z in pw]
    q=(eye(a.nrows())-a+r*l).inv()-r*l
    result=[]
    for n,m in pairs:
        overlap=arb(0)
        for d in range(1-m,n):
            h=sorted((0,n,d,d+m))
            v=l*u
            for first,last in zip(h,h[1:]):v=v*pw[last-first]*u
            overlap+=(v*r)[0,0]-g[n]*g[m]
        end=(l*u*pw[n]*u*q*u*pw[m]*u*r+l*u*pw[m]*u*q*u*pw[n]*u*r)[0,0]
        result.append((g[n],overlap+end))
    return result


def finite(g,k,n):
    f=arb_mat([[x] for x in g[:n]])
    t=arb_mat([[k[i,j] for j in range(n)] for i in range(n)])
    scale=ball(T*T)
    a=eye(n)-scale*t
    y=a.solve(f)
    mid=arb_mat([[z.mid()] for z in y.entries()])
    # Outward absolute row norms certify an independent residual solution bound.
    qinf=max(sum(abs(scale*t[i,j]) for j in range(n)).upper() for i in range(n))
    assert qinf<1
    residual=max(z.abs_upper() for z in (a*mid-f).entries())
    yerror=residual/(1-qinf)
    fsize=sum(abs(z) for z in f.entries())
    ff=(f.transpose()*f)[0,0]
    ftf=(f.transpose()*t*f)[0,0]
    fy=(f.transpose()*y)[0,0]
    value=50*scale*fy-32*scale*ff-12*scale**2*ftf
    alt=50*scale*(f.transpose()*mid)[0,0]-32*scale*ff-12*scale**2*ftf
    alt=alt+arb(0,(50*scale*fsize*yerror).abs_upper())
    assert value.overlaps(alt)
    return {"N":n,"direct":enclosure(value),"residual":enclosure(alt),
            "sT_max_abs_row_sum_upper":enclosure(qinf,12)["hi"],
            "sT_upper_scale":12,"residual_inf":enclosure(residual,60),
            "f_squared":enclosure(ff),"fTf":enclosure(ftf),"fY":enclosure(fy)}


def main():
    ctx.prec=256
    ns=(12,20,32,40,48,64)
    biggest=max(ns)
    components=[center_block(p,biggest) for p in range(3)]
    checks=[(1,1),(2,3),(4,3),(11,12),(32,32),(47,48),(64,1),(63,64)]
    for p,(gs,k) in enumerate(components):
        other=direct_coordinates(p,checks)
        for (n,m),(g,h) in zip(checks,other):
            assert gs[n-1].overlaps(g) and k[n-1,m-1].overlaps(h)
    gv=[x-2*y+z for x,y,z in zip(components[2][0],components[1][0],components[0][0])]
    kernel=components[2][1]-2*components[1][1]+components[0][1]
    data={"t":"109/500","precision_bits":ctx.prec,"full_spin_crosschecks":checks,"results":[]}
    for n in ns:
        row=finite(gv,kernel,n)
        data["results"].append(row)
        print(n,row["direct"],row["sT_max_abs_row_sum_upper"],flush=True)
    Path(__file__).with_suffix(".json").write_text(json.dumps(data,indent=2)+"\n")


if __name__=="__main__":
    main()
