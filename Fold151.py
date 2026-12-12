"""Recover the positive state from a single return root by reverse propagation.
Benchmark against every signed shift observable on the same physical section.
"""
from Fold150Return import shapes, pinning, root, transfer, bound, edges
import numpy as np
from scipy.linalg import eigh
from itertools import product
from math import cosh,sqrt,log
from pathlib import Path
import json


def occupation(B,route,R):
    initial=B
    stored=[]
    for P,Q in route:
        A,C,D,X=(B[np.ix_(i,j)] for i,j in [(P,P),(P,Q),(Q,P),(Q,Q)])
        Y=[D]
        for _ in range(R-2): Y.append(D+X@Y[-1])
        stored.append((P,Q,C,X,Y))
        B=A+C@Y[-1]
    G=np.ones((1,1))
    for P,Q,C,X,Y in reversed(stored):
        S=np.zeros((2*len(P),2*len(P)))
        S[np.ix_(P,P)]=G
        S[np.ix_(P,Q)]=G@Y[-1].T
        V=C.T@G
        Dbar=np.zeros_like(C)
        Xbar=np.zeros_like(X)
        for W in reversed(Y[:-1]):
            Dbar+=V
            Xbar+=V@W.T
            V=X.T@V
        S[np.ix_(Q,Q)]=Xbar
        S[np.ix_(Q,P)]=Dbar+V
        G=S
    counts=initial*G
    assert np.min(counts)>=0 and np.min(counts.sum(axis=1))>0
    visits=counts.sum(axis=1)
    nu=visits/visits.sum()
    assert np.max(np.abs(nu-counts.sum(axis=0)/visits.sum()))<1e-11
    return float(B[0,0]),nu,float(visits.sum())


def overlap(v):
    # C(G,A) = sum_i v_i v_{i xor G} (-1)^popcount(i & A).
    i=np.arange(len(v))
    X=v[i[:,None]^i]*v[None,:]
    length=1
    while length<len(v):
        block=X.reshape((len(v),-1,2*length))
        l,r=block[:,:,:length].copy(),block[:,:,length:].copy()
        block[:,:,:length]=l+r
        block[:,:,length:]=l-r
        length*=2
    return X


def enumerate_tiny(T,z,route,R):
    # Independent word enumeration. Lists of states contain both endpoints.
    size=len(T)
    A={(i,j):[(i,j)] for i in range(size) for j in range(size)}
    active=list(range(size))
    for P,Q in route:
        yes,no=[[active[i] for i in J] for J in (P,Q)]
        new={}
        for i,j in product(yes,repeat=2):
            words=[]
            for k in range(R):
                for q in product(no,repeat=k):
                    corners=(i,)+q+(j,)
                    blocks=[A[r,s] for r,s in zip(corners,corners[1:])]
                    for run in product(*blocks):
                        path=sum([b[:-1] for b in run],())+(j,)
                        words.append(path)
            assert len(words)==len(set(words))
            new[i,j]=words
        active=yes
        A=new
    words=next(iter(A.values()))
    total=0
    visits=np.zeros(len(T))
    for w in words:
        assert w[0]==w[-1] and w[0] not in w[1:-1]
        p=np.prod([z*T[i,j] for i,j in zip(w,w[1:])])
        total+=p
        for i in w[:-1]:
            visits[i]+=p
    a,u,m=occupation(z*T,route,R)
    assert abs(total-a)<1e-11 and abs(m-visits.sum())<1e-11
    assert np.max(np.abs(visits/visits.sum()-u))<1e-12
    return dict(words=len(words),visits=list(visits),F=total)


def cases(name,K,order,anchor,Rs):
    points=shapes[name]
    N=len(points)
    T,alpha=transfer(points,K)
    a,V=eigh(T,subset_by_index=(len(T)-1,len(T)-1))
    h=np.abs(V[:,0])
    assert np.max(np.abs(T@h-alpha*h))<1e-10
    exact=overlap(h)
    i,j=edges(points)[0]
    pair=(1<<i)+(1<<j)
    four=15 if N>=4 else 0
    route,D,eff=pinning(points,order,anchor)
    gamma=1/cosh(K*N)
    A=(T+T[:,::-1])/2
    assert np.min(A-gamma*alpha*np.outer(h,h))>=-1e-12
    row=[]
    for R in Rs:
        z=root(T,route,R)
        F,nu,M=occupation(z*T,route,R)
        mu=(nu+nu[::-1])/2
        x=np.sqrt(mu)
        v=T@x
        lam=float(x@v)
        res=float(np.linalg.norm(v-lam*x))
        fidelity=float(x@h)
        sine=float(np.linalg.norm(x-fidelity*h))
        L=1+bound(K,D,eff,R)[1]
        universal=2*sqrt(cosh(K*N)*(1-1/L))
        upper=min(max(v/x),L/z)
        d=lam-(1-gamma)*upper
        temple=None
        if d>0:
            temple=lam+res**2/d
            assert alpha <= temple+2e-11*alpha
            assert sine <= res/d+1e-9
        post=min(2,universal,2*res/d if d>0 else 2)
        obtained=overlap(x)
        diff=np.abs(obtained-exact)
        assert abs(F-1)<1e-7
        assert 1/z<=lam+1e-11 and lam<=alpha+1e-11
        assert 2*sine<=universal+1e-9
        assert diff.max()<=min(2*sine,post)+1e-10
        assert float(mu@np.log(z*v/x))>=-1e-9
        item=dict(R=R,z=z,root_residual=F-1,mean_length=M,root_relerr=z*alpha-1,
                  rayleigh=lam,rayleigh_relerr=1-lam/alpha,residual_norm=res,
                  temple=temple,collatz=max(v/x),sin_angle=sine,universal=universal,
                  residual_bound=2*res/d if d>0 else None,post_bound=post,
                  pair=obtained[0,pair],four=obtained[0,four],all_obs_max=float(diff.max()),
                  all_obs_argmax=list(map(int,np.unravel_index(np.argmax(diff),diff.shape))))
        if N==2 and R<=3:item['enumerated']=enumerate_tiny(T,z,route,R)
        row.append(item)
    print(name,anchor,K,'R, gap, Rayleigh, obs, post',
          [(p['R'],*(f"{p[k]:.4g}" for k in ('root_relerr','rayleigh_relerr','all_obs_max','post_bound')))
           for p in row],flush=True)
    return dict(shape=name,N=N,order=order,anchor=anchor,K=K,alpha=alpha,gamma=gamma,
                exact_pair=exact[0,pair],pair_mask=pair,exact_four=exact[0,four],four_mask=four,
                samples=row)


if __name__=='__main__':
    near=0.221654626
    out=[cases('bond',log(5/4),'lex','plus',[2,3,4,8,16]),
         cases('square',near,'lex','plus',[2,4,8,16,32]),
         cases('fork',near,'center','checker',[2,4,8,16,32]),
         cases('2x3',near,'lex','plus',[2,4,8,16,32]),
         cases('2x3',log(5/4),'center','checker',[2,4,8,16,32]),
         cases('2x4',near,'lex','plus',[2,4,8,16,32]),
         cases('3x3',near,'lex','plus',[2,4,8,16,32]),
         cases('3x3',near,'center','checker',[2,4,8,16,32]),
         cases('3x3',0.45,'lex','plus',[2,4,8,16,32])]
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')

