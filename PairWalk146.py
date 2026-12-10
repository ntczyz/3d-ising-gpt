"""Ordered non-colliding switch-port walks on Z², with adjacency jump rate 1."""
from collections import Counter
from fractions import Fraction as F
from math import comb,factorial
from pathlib import Path
import json
import numpy as np

zero=(0,0)
dirs=((1,0),(-1,0),(0,1),(0,-1))

def neighbors(x):
    return [(x[0]+d,x[1]+e) for d,e in dirs]

def coefficients(N):
    W=[Counter({zero:1})]
    for n in range(N):
        z=Counter()
        for x,v in W[-1].items():
            for y in neighbors(x):z[y]+=v
        W.append(z)
    out={}
    for i in range(N+1):
        st=Counter({(x,zero):c for x,c in W[i].items() if x!=zero})
        for j in range(N+1-i):
            for k in range(N+1-i-j):
                val=sum(v*W[k][y] for (x,y),v in st.items() if x==zero)
                if val:out[(i,j,k)]=val
            if i+j>=N:break
            ns=Counter()
            for (x,y),v in st.items():
                for z in neighbors(x):
                    if z!=y:ns[z,y]+=v
                for z in neighbors(y):
                    if z!=x:ns[x,z]+=v
            st=ns
    # Independent first-hit renewal, translating a meeting to the origin.
    def line(i,j):
        p=Counter()
        for h in range(j+1):
            for z,v in W[j-h].items():
                p[z]+=comb(j,h)*v*W[i+h][z]
        return +p
    lines={(i,j):line(i,j) for i in range(N+1) for j in range(N+1-i)}
    first={}
    for i in range(N+1):
        for j in range(N+1-i):
            h=lines[i,j].copy()
            for r in range(j):
                for (x,y),v in first[i,r].items():
                    for (dx,dy),b in lines[0,j-r].items():h[x+dx,y+dy]-=v*b
            assert all(v>=0 for v in h.values())
            first[i,j]=+h
            for k in range(N+1-i-j):
                free=sum(comb(j,m)*W[i+m][zero]*W[j-m+k][zero] for m in range(j+1))
                meet=sum(v*lines[k,j-r][z] for r in range(j+1) for z,v in first[i,r].items())
                assert free-meet==out.get((i,j,k),0)
    return out

def step(t,upper,total,divisor):
    assert int(t.max())*2*t.ndim+divisor<2**63
    z=np.zeros_like(t)
    for a in range(t.ndim):
        q=[slice(None)]*t.ndim;r=q.copy()
        q[a]=slice(1,None);r[a]=slice(None,-1)
        z[tuple(q)]+=t[tuple(r)]
        z[tuple(r)]+=t[tuple(q)]
    if t.ndim==4:
        dim=t.shape[0]
        ii=np.arange(dim**2)
        z.reshape(dim**2,dim**2)[ii,ii]=0
    z=(z+(divisor-1 if upper else 0))//divisor
    assert int(z.max())+int(total.max())<2**63
    total+=z
    return z

def half(R,M,S,upper):
    dim=2*R+1
    init=np.zeros((dim,dim),dtype=np.int64);init[R,R]=S
    t=init;total=t.copy()
    for k in range(1,M+1):t=step(t,upper,total,k)
    st=np.zeros((dim,dim,dim,dim),dtype=np.int64)
    st[:,:,R,R]=total
    st[R,R,R,R]=0
    t=st;total=t.copy()
    for k in range(1,M+1):t=step(t,upper,total,2*k)
    mat=total.reshape(dim**2,dim**2)
    return F(sum(int(a)*int(b) for a,b in zip(mat.flat,mat.T.flat)),S**2)

def numeric(R=12,M=38,S=2**52):
    # e^4 < 55 by its positive power series, bounded from term 20 geometrically.
    exp4=sum(F(4)**i/factorial(i) for i in range(20))+F(4)**20/factorial(20)/(1-F(4,21))
    assert exp4<55
    # One coordinate's free bridge reflected at R+1, displacement 2(R+1).
    # I_0(4)<12 by the same positive-series bound.
    i0=sum(F(4)**j/factorial(j)**2 for j in range(10))
    i0+=F(4)**10/factorial(10)**2/(1-F(4,121))
    assert i0<12
    m=2*(R+1)
    boundary=8*12**3*F(2)**m/factorial(m)/(1-F(4,m+1))
    tail=F(4)**(M+1)/factorial(M+1)/(1-F(4,M+2))
    tails=4*55**3*tail
    lo=half(R,M,S,False);hi=half(R,M,S,True)
    final=hi+tails+boundary
    def out(q,n,up=False):
        r=q*10**n
        return (-((-r.numerator)//r.denominator)) if up else r.numerator//r.denominator
    return dict(R=R,M=M,S=S,
                integer_rounded_truncated_interval=[str(lo),str(hi)],
                time_tail_upper=str(tails),spatial_tail_upper=str(boundary),
                interval_1e14=[out(lo,14),out(final,14,True)])

def main():
    c=coefficients(10)
    timings={n:sum(F(v,factorial(i)*factorial(j)*factorial(k))
                   for (i,j,k),v in c.items() if i+j+k==n) for n in (4,6,8,10)}
    val=numeric()
    data={'adjacency_rate_per_edge':1,'max_total_degree':10,
          'positive_n_ijk':{f'{i} {j} {k}':v for (i,j,k),v in sorted(c.items())},
          'equal_gaps_tau_coefficients':{str(k):str(v) for k,v in timings.items()},
          'a=b=c=tau=1':val}
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n')
    print(timings);print(val)

if __name__=='__main__':main()
