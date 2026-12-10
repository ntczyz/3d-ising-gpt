"""Actual finite-cross-section, infinite-longitudinal Ising vs hard-core continuum-time limit."""
from itertools import combinations,permutations
from pathlib import Path
import json
import math
import numpy as np
from scipy.linalg import eigh,expm
import mpmath as mp

def get_graph(name):
    if name=='C4':
        return 4,[(0,1),(1,2),(2,3),(3,0)],0
    return 6,[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)],1

def hard_core(G,tau,A,B,C):
    n,edges,o=G
    g=np.zeros((n,n))
    for i,j in edges:g[i,j]=g[j,i]=1
    two=list(combinations(range(n),2))
    q=np.zeros((len(two),len(two)))
    for i,S in enumerate(two):
        for j,T in enumerate(two):
            a=set(S)-set(T);b=set(T)-set(S)
            if len(a)==len(b)==1:q[i,j]=g[a.pop(),b.pop()]
    k=lambda d:expm(tau*d*g)
    def h(d):
        K=k(d)
        return np.array([K[o,a+b-o] if o in (a,b) else 0 for a,b in two])
    return (h(A)@expm(tau*B*q)@h(C)+k(A+B)[o,o]*k(B+C)[o,o]-k(A+B+C)[o,o]*k(B)[o,o])/2

def ordered_hard_core(G,tau,A,B,C):
    n,edges,o=G;basis=list(permutations(range(n),2))
    g=np.zeros((n,n))
    for i,j in edges:g[i,j]=g[j,i]=1
    q=np.array([[g[x,a]*(y==b)+g[y,b]*(x==a) for a,b in basis] for x,y in basis])
    left=expm(tau*A*g)[o];right=expm(tau*C*g)[o]
    L=np.array([left[x] if y==o else 0 for x,y in basis])
    R=np.array([right[y] if x==o else 0 for x,y in basis])
    return L@expm(tau*B*q)@R

def spin_weight(i,edges,t):
    w=1
    for a,b in edges:
        w*=1+t*(1-2*(((i>>a)^(i>>b))&1))
    return w

def true_scaled(G,t,v,A,B,C):
    n,edges,o=G
    states=range(1<<n)
    e=[i for i in states if i.bit_count()%2==0]
    d=[i for i in states if i.bit_count()%2==1]
    even_to_odd=[d.index(i^(1<<o)) for i in e]
    W=np.array([[(-1)**((i&j).bit_count()) for j in states] for i in states])/math.sqrt(1<<n)
    half=(W*np.sqrt([spin_weight(i,edges,t) for i in states]))@W.T
    P=(half*[v**i.bit_count() for i in states])@half
    b,E=eigh(P[np.ix_(e,e)],driver='evd')
    a,O=eigh(P[np.ix_(d,d)],driver='evd')
    rho=b[-1];a=a/(rho*v);b=b[:-1]/(rho*v*v)
    # True central spin is Walsh occupation toggle, since H^(1/2) commutes with U.
    M=E.T@O[even_to_odd,:]
    c=M[-1,:];w=c*c
    p=a**A;r=a**C
    hA=M[:-1,:]@(c*p);hC=M[:-1,:]@(c*r)
    Epart=np.dot(hA*b**B,hC)
    # Pairwise-difference representation cancels all vacuum contributions exactly.
    corr=sum(w[i]*w[j]*(a[i]*a[j])**B*(p[i]-p[j])*(r[i]-r[j])
             for i,j in combinations(range(len(w)),2))
    return (Epart-corr)/2

def raw_multiprecision(G,t,v,A,B,C):
    """Original spin basis, 150-digit moments, no scaled-spectral subtraction."""
    n,edges,o=G
    ss=range(1<<n)
    h=[mp.sqrt(spin_weight(i,edges,t)) for i in ss]
    mat=mp.matrix([[h[i]*h[j]*((1-v)/2)**((i^j).bit_count())*
                    ((1+v)/2)**(n-(i^j).bit_count()) for j in ss] for i in ss])
    ev,V=mp.eigsy(mat)
    rho=ev[mat.rows-1];P=mat/rho;vac=V[:,mat.rows-1]
    U=mp.diag([1-2*((i>>o)&1) for i in ss]);uv=U*vac
    gs=lambda d:mp.fdot(uv,(P**d)*uv)
    four=mp.fdot(uv,(P**A)*U*(P**B)*U*(P**C)*uv)
    return (four-gs(A)*gs(C)+gs(A+B)*gs(B+C)-gs(A+B+C)*gs(B))/(2*v**(A+2*B+C))

def run():
    tau=0.4;gaps=(1,2,1)
    out={}
    for name in ('C4','3x2'):
        G=get_graph(name);limit=hard_core(G,tau,*gaps);ordered=ordered_hard_core(G,tau,*gaps)
        assert abs(limit-ordered)<1e-12
        rows=[]
        for N in (10,20,40,80,160):
            t=tau/N;a,b,c=[N*d for d in gaps]
            fixed=true_scaled(G,t,1/3,a,b,c);same=true_scaled(G,t,t,a,b,c)
            assert all(np.isfinite(k) for k in (limit,fixed,same))
            rows.append(dict(N=N,fixed_v=fixed,uniform=same,
                             fixed_minus_limit=fixed-limit,uniform_minus_limit=same-limit))
        assert all(abs(rows[j+1]['fixed_minus_limit'])<abs(rows[j]['fixed_minus_limit'])
                   and abs(rows[j+1]['uniform_minus_limit'])<abs(rows[j]['uniform_minus_limit'])
                   for j in range(len(rows)-1))
        out[name]={'site':G[2],'tau':tau,'macroscopic_gaps':gaps,'limit':limit,
                   'ordered_killed_limit':ordered,'rows':rows}
    # Independent physical spin calculation where the four raw moments cancel to >55 digits.
    with mp.workdps(150):
        G=get_graph('C4');N=10;t=mp.mpf(2)/(5*N)
        for label,v in [('fixed_v',mp.mpf(1)/3),('uniform',t)]:
            y=raw_multiprecision(G,t,v,10,20,10)
            assert abs(float(y)-out['C4']['rows'][0][label])<1e-10
            out['C4'].setdefault('independent_150_decimal_spin_basis',{})[label]=mp.nstr(y,35)
    # A planar boundary port has exactly zero defect; ordered noncollision
    # also forbids exchange on this one-sided path.
    boundary=(3,[(0,1),(1,2)],0)
    neg=ordered_hard_core(boundary,tau,*gaps)
    v0=true_scaled(boundary,tau/10,1/3,10,20,10)
    v1=true_scaled(boundary,tau/10,tau/10,10,20,10)
    assert abs(neg)<1e-14 and max(abs(v0),abs(v1))<1e-11
    out['path3_boundary_control']={'ordered_limit':neg,'fixed_v_N10':v0,'equal_N10':v1}
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    for name in ('C4','3x2'):
        tab=out[name]
        print(name,'limit',tab['limit'])
        for row in tab['rows']:print(row['N'],row['fixed_v'],row['uniform'])
if __name__=='__main__':run()
