"""Local spin distributions under the R=2 word law. Free horizontal transfer.
Principal data use coordinates read on a torus, as in Renewal151.
"""
from Fold150Return import pinning, root, transfer, rectangle
from Fold151 import occupation
import numpy as np
from itertools import product
from math import tanh, log
from pathlib import Path
import json
from fractions import Fraction as Q


def powers(T,z,route):
    B=z*T
    active=np.arange(len(B))
    record=[]
    for Y,N in route:
        Bpq=B[np.ix_(Y,N)]
        record.append([B,Y,N,active[N]])
        B=B[np.ix_(Y,Y)]+Bpq@Bpq.T
        active=active[Y]
    mass=float(B[0,0])
    G=np.ones((1,1))/mass
    for k in range(len(record)-1,-1,-1):
        B,Y,N,_=record[k]
        C=B[np.ix_(Y,N)]
        Q=G@C
        record[k].extend([G,Q])
        S=np.zeros_like(B)
        S[np.ix_(Y,Y)]=G
        S[np.ix_(Y,N)]=Q
        S[np.ix_(N,Y)]=Q.T
        G=S
    return record,active[0],mass


def local(T,z,route):
    rec,anchor,mass=powers(T,z,route)
    n=len(T).bit_length()-1
    nstates=len(T)
    spins=1.-2*((np.arange(nstates)[:,None]>>np.arange(n))&1)
    _,nu,mean=occupation(z*T,route,2)
    freqs=np.zeros((n,nstates,2,2))
    rank=np.zeros(nstates,dtype=int)
    for i in range(n):
        # Timestamp first departure. L[a,c]=F[c,a] by path reversal.
        F=z*T*spins[:,i]
        for step,(B,Y,N,mid,G,Q) in enumerate(rec):
            C=B[np.ix_(Y,N)]
            L=F[np.ix_(N,Y)].T
            # Constant, one signed endpoint, two signed endpoints.
            # G is the sensitivity to the current collapsed arc.
            total=(C*Q).sum(axis=0)
            single=(L*Q).sum(axis=0)
            double=(L*(G@L)).sum(axis=0)
            rank[mid]=step
            for u,v in product((0,1),repeat=2):
                a,b=1-2*u,1-2*v
                freqs[i,mid,u,v]=(total+(a+b)*single+a*b*double)/4
            F=F[np.ix_(Y,Y)]+F[np.ix_(Y,N)]@C.T
        rank[anchor]=n
        first=F[0,0]/mass
        p=np.array([(1+first)/2,(1-first)/2])
        freqs[i,anchor]=np.outer(p,p)
    freqs*=mass/mean
    assert np.max(np.abs(freqs.sum(axis=(2,3))-nu[None,:]))<1e-10
    assert freqs.min()>-1e-12
    return spins,freqs,rank,mean/mass


def summary(h,w,K,order='lex',anchor='plus',full=False,periodic=False,quiet=False):
    P=rectangle(h,w)
    T,alpha=transfer(P,K)
    if periodic:
        from scipy.linalg import eigh
        assert h>=3 and w>=3
        spin=1.-2*((np.arange(len(T))[:,None]>>np.arange(len(P)))&1)
        field=sum(spin[:,i*w]*spin[:,i*w+w-1] for i in range(h))
        field+=sum(spin[:,j]*spin[:,j+(h-1)*w] for j in range(w))
        H=np.exp(K*field/2)
        T=T*H[:,None]*H[None,:]
        alpha=float(eigh(T,subset_by_index=(len(T)-1,len(T)-1),eigvals_only=True)[0])
    route,D,eff=pinning(P,order,anchor)
    z=root(T,route,2)
    S,freq,rank,mean=local(T,z,route)
    n=len(P)
    def pos(x,y):return (x%h)*w+(y%w)
    # joint over center sign and six neighbors. Bits are flipped signs.
    joint=np.zeros((2,64))
    within=np.zeros((2,64))
    weights=np.zeros((n+1,2,64))
    inner=0
    closure=0.
    checked=0
    active=np.arange(len(S))
    pinpos={}
    for k,(yes,no) in enumerate(route):
        which=int(active[yes[0]]^active[no[0]])
        assert which.bit_count()==1
        pinpos[which.bit_length()-1]=k
        active=active[yes]
    for i,(x,y) in enumerate(P):
        nbr=[pos(x-1,y),pos(x+1,y),pos(x,y-1),pos(x,y+1)]
        center=(S[:,i]<0).astype(int)
        st=((S[:,nbr]<0).astype(int))@np.array([1,2,4,8])
        inside=(0<x<h-1 and 0<y<w-1)
        Xloc=S[:,nbr].sum(axis=1)
        if inside:inner+=1
        for u,v in product((0,1),repeat=2):
            j=st+16*u+32*v
            f=freq[i,:,u,v]
            if inside or periodic:
                good=np.nonzero((S[:,i]>0)&(rank<pinpos[i]))[0]
                flipped=good^(1<<i)
                assert (rank[good]==rank[flipped]).all()
                if len(good):
                    field=Xloc[good]+(1-2*u)+(1-2*v)
                    defect=np.abs(f[good]-np.exp(2*K*field)*f[flipped])
                    closure=max(closure,float(defect.max()))
                    checked+=len(good)
            np.add.at(joint,(center,j),f/n)
            if inside:np.add.at(within,(center,j),f)
            np.add.at(weights,(rank,center,j),f/n)
    joint=(joint+joint[::-1,::-1])/2
    assert abs(joint.sum()-1)<1e-11
    weights=(weights+weights[:,::-1,::-1])/2
    assert np.max(np.abs(weights.sum(axis=0)-joint))<1e-12
    X=1.-2*((np.arange(64)[:,None]>>np.arange(6))&1)
    total=X.sum(axis=1)
    conditional=np.tanh(K*total)
    def inspect(J):
        M=J.sum(axis=0)
        true=J[0]-J[1]
        proj=M*conditional
        e=true@X/1.
        hb=proj@X
        return dict(mass=J.sum(),bond=float(e.mean()),xy=float(e[:4].mean()),vertical=float(e[-2:].mean()),
                    horizontal_pair=float(M@(X[:,0]*X[:,1])),vertical_pair=float(M@(X[:,4]*X[:,5])),
                    four=float(true@(X[:,0]*X[:,2]*X[:,4])),
                    projected_bond=float(hb.mean()),defect=float((e-hb).mean()),
                    dlr=float(np.abs(true-proj).sum()/2),
                    star_masses=[float(M[total==k].sum()) for k in (-6,-4,-2,0,2,4,6)])
    raw=inspect(joint)
    levels=[inspect(J) for J in weights]
    # Occupancy partition aligns exactly with elimination ranks.
    assert abs(levels[-1]['mass']-1/mean)<1e-10
    out=dict(shape=[h,w],K=K,order=order,anchor=anchor,periodic=periodic,z=z,alpha=alpha,
             log_loss=log(alpha*z),mean_length=mean,uniform=raw,
             interior=inspect((within+within[::-1,::-1])/(2*inner)) if inner else None,
             levels=levels)
    p=[sum(x['mass'] for x in levels[j:]) for j in range(len(levels))]
    assert abs(p[0]-1)<1e-10
    assert closure<1e-11
    out.update(prefix_probabilities=p,rank_mean=sum(p),
               max_suffix_mean=max(sum(p[j:])/p[j] for j in range(len(p))),
               safe_pairs_checked=checked,safe_max_abs=closure)
    if full:out['star']=joint.tolist()
    if not quiet:print(h,w,order,anchor,'mean/bond/hb/dlr',[round(a,6) for a in
          [mean,raw['bond'],raw['projected_bond'],raw['dlr']]],
          'level mass',[round(r['mass'],4) for r in levels],
          'defect',[round(r['defect'],4) for r in levels],flush=True)
    return out


def finite_pair(a,b,h,w,depth,positive):
    """Exact central vertical bond on h x w x (2*depth) box.
    Free or plus conditions on all faces. q=a/b=e^K.
    """
    n=h*w
    P=rectangle(h,w)
    d=[(i,j) for i,(x,y) in enumerate(P) for j,(u,v) in enumerate(P)
       if i<j and abs(x-u)+abs(y-v)==1]
    outside=[4-sum(i in e for e in d) for i in range(n)]
    def H(x,surface):
        neg=sum(((x>>i)^(x>>j))&1 for i,j in d)
        ne=len(d)
        if positive:
            ne+=sum(outside)+n*surface
            neg+=sum((outside[i]+surface)*((x>>i)&1) for i in range(n))
        return a**(2*(ne-neg))*b**(2*neg)
    def vertical(v):
        for i in range(n):
            v=[a*a*x+b*b*v[j^(1<<i)] for j,x in enumerate(v)]
        return v
    H0=[H(x,0) for x in range(1<<n)]
    v=[H(x,1) for x in range(1<<n)]
    for _ in range(depth-1):
        v=[x*y for x,y in zip(H0,vertical(v))]
    mid=(h//2)*w+w//2
    source=[(-1 if (x>>mid)&1 else 1)*y for x,y in enumerate(v)]
    def bil(w):return sum(x*y for x,y in zip(w,vertical(w)))
    return Q(bil(source),bil(v))


def exact_bounds():
    out=[]
    for a,b in [(5,4),(3134,2511)]:
        for h,w,l in [(1,1,1),(2,2,2),(3,3,2),(3,3,4),(3,4,4),(4,4,5)]:
            lo=finite_pair(a,b,h,w,l,False)
            hi=finite_pair(a,b,h,w,l,True)
            assert 0<lo<hi<1
            if out and out[-1]['q']==f'{a}/{b}':
                assert prev_lo<=lo and hi<=prev_hi
            prev_lo,prev_hi=lo,hi
            out.append(dict(q=f'{a}/{b}',K=log(a/b),shape=[h,w,2*l],
                            lower=float(lo),upper=float(hi),
                            numerator_lo=str(lo.numerator),denominator_lo=str(lo.denominator),
                            numerator_hi=str(hi.numerator),denominator_hi=str(hi.denominator)))
            print(a,b,h,w,l,float(lo),float(hi),flush=True)
    return out


if __name__=='__main__':
    K=0.221654626
    data=[summary(h,w,K,full=True) for h,w in [(2,2),(2,3),(2,4),(3,3),(2,5)]]
    for order,anchor in [('center','plus'),('lex','checker'),('center','checker'),('shuffle','stripe')]:
        data.append(summary(3,3,K,order=order,anchor=anchor,full=True))
    data.extend(summary(3,3,K,o,a,True,per) for o,a,per in
                product(['center','lex','edges'],['plus','checker'],[False,True])
                if per or o=='edges')
    data.append(summary(3,3,log(5/4)))
    Path(__file__).with_suffix('.json').write_text(json.dumps(dict(local=data),indent=2)+'\n',encoding='utf8')
    exact=exact_bounds()
    # An exactly bracketed K. Taylor terms beyond degree 12 form a tail
    # bounded above by twice the degree-13 term, since K<1/2.
    from math import factorial
    target=Q(221654626,10**9)
    partial=sum(target**i/factorial(i) for i in range(13))
    assert Q(503,403)<partial<partial+2*target**13/factorial(13)<Q(2349,1882)
    lower=finite_pair(503,403,4,4,5,False)
    upper=finite_pair(2349,1882,4,4,5,True)
    print('exact K bracket',float(lower),float(upper))
    exact.append(dict(K=str(target),q_interval=['503/403','2349/1882'],shape=[4,4,10],
                      lower=float(lower),upper=float(upper),
                      numerator_lo=str(lower.numerator),denominator_lo=str(lower.denominator),
                      numerator_hi=str(upper.numerator),denominator_hi=str(upper.denominator)))
    Path(__file__).with_suffix('.json').write_text(json.dumps(dict(local=data,exact=exact),indent=2)+'\n',encoding='utf8')
