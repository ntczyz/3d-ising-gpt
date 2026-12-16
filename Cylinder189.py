"""Rigorous integer Perron residual enclosures, using either the
infinite-plane marginal, free sides, or all-plus cylinder walls.
All comparisons are done by exact integers and rational numbers.
"""
from fractions import Fraction as F
from math import prod
from hashlib import sha256
from TreeKernel189 import background,grid
from Build189 import save

def spinweight(pts,t,wired):
    ix={x:i for i,x in enumerate(pts)}
    edges=[]
    wall=[]
    for i,(x,y) in enumerate(pts):
        for z in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
            if z in ix:
                if ix[z]>i:edges.append((i,ix[z]))
            elif wired:wall.append(i)
    p,q=t.numerator,t.denominator
    edge=[q+p,q-p]
    return [prod(edge[((mask>>i)^(mask>>j))&1] for i,j in edges)*
           prod(edge[(mask>>i)&1] for i in wall) for mask in range(1<<len(pts))]

def sweep(z,a,b):
    # product of the 2 by 2 matrices [[a,b],[b,a]]
    out=z.copy()
    stride=1
    while stride<len(out):
        for j in range(0,len(out),2*stride):
            for i in range(j,j+stride):
                u,v=out[i],out[i+stride]
                out[i]=a*u+b*v
                out[i+stride]=a*v+b*u
        stride*=2
    return out

def trial(n,a,b,w,digits=42):
    assert min(w)>0
    Q=10**digits
    old=[Q]*(1<<n)
    H=max(w)
    thin=[(v*Q+H//2)//H for v in w]
    for j in range(1,300):
        z=sweep([x*y for x,y in zip(old,thin)],a,b)
        cap=max(z)
        new=[(v*Q+cap//2)//cap for v in z]
        if max(abs(i-k) for i,k in zip(new,old))<=10**10:
            assert min(new)>0
            return j,new
        old=new
    # A trial vector need not be a converged eigenvector.
    assert min(old)>0
    return j,old

def bracket(u,digits=16):
    M=10**digits
    return [int((u.numerator*M)//u.denominator),int(-((-u.numerator*M)//u.denominator))]

def evaluate(pts,t,w,err=F(0),digits=16):
    p,q=t.numerator,t.denominator
    a=q+p
    b=q-p
    n=len(pts)
    assert pts[0]==(0,0) and 0<=err<1
    steps,v=trial(n,a,b,w)
    z=[i*j for i,j in zip(v,w)]
    mark=[-x if i&1 else x for i,x in enumerate(z)]
    c=sweep(z,a,b)
    d=sweep(mark,a,b)
    value=F(sum(x*y for x,y in zip(mark,d)),sum(x*y for x,y in zip(z,c)))
    best=worst=0
    for i in range(1,len(c)):
        if c[i]*v[best]>c[best]*v[i]:best=i
        if c[i]*v[worst]<c[worst]*v[i]:worst=i
    cond=F(c[best]*v[worst],c[worst]*v[best])*(1+err)/(1-err)
    share=F(b,a)**n
    delta=(cond-1)/share
    assert 0<=delta<1
    confidence=((1-delta)*(1-err)/(1+err))**2
    margin=2*(1-confidence)
    interval=[bracket(value-margin,digits)[0],bracket(value+margin,digits)[1]]
    info=dict(iterations=steps,denominator=10**digits,center=bracket(value,digits),
           lower=interval[0],upper=interval[1],ratio_excess_upper_1e35=bracket(cond-1,35)[1],
           pf_osc_upper_1e30=bracket(delta,30)[1],epsilon=str(share),
           error_upper_1e30=bracket(margin,30)[1],
           trial_sha256=sha256(str(v).encode()).hexdigest())
    return info
def case(pts,t,yfirst=False,precision=53):
    w,err,ref=background(pts,t,precision,yfirst)
    low=evaluate(pts,t,w,err)
    free=evaluate(pts,t,spinweight(pts,t,False))
    high=evaluate(pts,t,spinweight(pts,t,True))
    assert low['lower']<=high['upper']
    assert free['lower']<=low['upper']
    gap=high['upper']-low['lower']
    return dict(points=pts,t=str(t),plane=ref,free=free,lower=low,upper=high,width=gap)
def run():
    t=F(109,500)
    rows=[]
    for R in (0,1,2):
        u=case(grid(R),t)
        rows.append(u)
        print(R,[u[k]['lower'] for k in ('free','lower','upper')],u['width'],flush=True)
    for i in range(2):
        assert rows[i]['lower']['upper']<=rows[i+1]['lower']['lower']
        assert rows[i]['upper']['lower']>=rows[i+1]['upper']['upper']
    w,err,ref=background(grid(2),t,55,True)
    alt=evaluate(grid(2),t,w,err)
    last=rows[-1]['lower']
    assert alt['lower']<=last['upper'] and last['lower']<=alt['upper']
    save('Cylinder',dict(rows=rows,independent_tree=alt,second_plane=ref))
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    run()
