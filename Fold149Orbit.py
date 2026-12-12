"""Exact fixed-temperature orbit and compressed PF checks; exp(K)=5/4."""
from itertools import permutations
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json
import numpy as np


def star():
    return 4,[(0,1),(0,2),(0,3)],1,[(0,*p) for p in permutations([1,2,3])]


def grid(h,w):
    idx=lambda i,j:i*w+j
    edges=[]
    black=0
    for i in range(h):
        for j in range(w):
            if (i+j)%2==0:black|=1<<idx(i,j)
            for u,v in [(i+1,j),(i,j+1)]:
                if u<h and v<w:edges.append((idx(i,j),idx(u,v)))
    group=[]
    for reverse_i in (False,True):
        for reverse_j in (False,True):
            for swap in range(2 if h==w else 1):
                group.append(tuple(idx(j,i) if swap else idx(i,j)
                                   for i in (reversed(range(h)) if reverse_i else range(h))
                                   for j in (reversed(range(w)) if reverse_j else range(w))))
    return h*w,edges,black,group


def quotient(n,edges,group):
    size=1<<n
    def canonical(x):
        y=min(sum(((x>>i)&1)<<j for j,i in enumerate(g)) for g in group)
        return min(y,min((size-1)^sum(((x>>i)&1)<<j for j,i in enumerate(g)) for g in group))
    label=list(map(canonical,range(size)))
    reps=sorted(set(label))
    new={s:j for j,s in enumerate(reps)}
    ind=[new[s] for s in label]
    counts=Counter(ind)
    def d(x):
        m=sum(((x>>a)^(x>>b))&1 for a,b in edges)
        return 4**m*5**(len(edges)-m)
    D=list(map(d,range(size)))
    vertical=[25**(n-i)*16**i for i in range(n+1)]
    def entry(x,y):
        return D[x]*D[y]*vertical[(x^y).bit_count()]
    T=np.zeros((len(reps),len(reps)),dtype=object)
    for i,x in enumerate(reps):
        for y in range(size):T[i,ind[y]]+=entry(x,y)
    for i in range(len(reps)):
        for j in range(len(reps)):
            assert counts[i]*T[i,j]==counts[j]*T[j,i]
    return T,ind,entry


def propagate(v,n,edges):
    def gate(v,predicate,flip,c,d,den):
        nxt=[0]*len(v)
        for a,x in enumerate(v):
            if predicate(a):
                nxt[a]+=x*c
                nxt[a^flip]+=x*d
            else:
                nxt[a]+=x*den
        return nxt
    def H(v):
        for i,j in edges:
            v=gate(v,lambda u:((u>>(n+i))^(u>>(n+j)))&1,(1<<i)^(1<<j),41,9,40)
        return v
    v=H(v)
    for i in range(n):v=gate(v,lambda a:(a>>i)&1,1<<(n+i),881,800,369)
    return H(v)


def fwht(x):
    x=list(x)
    step=1
    while step<len(x):
        for i in range(0,len(x),2*step):
            for j in range(i,i+step):
                x[j],x[j+step]=x[j]+x[j+step],x[j]-x[j+step]
        step*=2
    return x


def check(data,depth=8):
    n,edges,B,group=data
    T,ind,entry=quotient(n,edges,group)
    N=1<<n
    full=N-1
    den=20**len(edges)*41**n
    U=full|(B<<n)
    x=np.ones(T.shape[0],dtype=object)
    brute=n<=6
    if brute:
        signal=[int(a&full==full) for a in range(N*N)]
        loop=[int(a==U) for a in range(N*N)]
        direct=np.asarray([[entry(i,j) for j in range(N)] for i in range(N)],dtype=object)
        power=np.eye(N,dtype=object)
    steps=[]
    eps=Q(2*20**n,25**n+16**n)
    for k in range(1,depth+1):
        y=T@x
        ratios=[Q(b,a*den) for a,b in zip(x,y)]
        lo,hi=min(ratios),max(ratios)
        if k>1:
            assert a0<=lo<=hi<=a1
            assert hi-lo<=(1-eps)*(a1-a0)
        a0,a1=lo,hi
        x=y
        v=[x[j] for j in ind]
        assert 2*max(v)**2<=sum(a*a for a in v)
        line={'k':k,'perron_lower':float(lo),'perron_upper':float(hi)}
        if brute:
            signal=propagate(signal,n,edges)
            loop=propagate(loop,n,edges)
            scale=4**(k*len(edges))
            for F in range(N):
                coeff=fwht([v[j]*v[j^B^F] for j in range(N)])
                for S in range(N):
                    assert N*signal[S|(F<<n)]==coeff[full^S]*scale
                    if coeff[full^S]:
                        assert (full^S).bit_count()%2==0
                        assert ((full^S)&(B^F)).bit_count()%2==0
            power=power@direct
            assert N*loop[U]==scale*int((power*power).sum())
            assert N*signal[U]==scale*sum(a*a for a in v)
            line['signal_support']=sum(bool(a) for a in signal)
            line['single_return_support']=sum(bool(a) for a in loop)
        steps.append(line)
    return {'sites':n,'edges':len(edges),'compressed_dimension':len(T),
            'full_pauli_dimension':N*N,'exact_full_orbit_comparison':brute,
            'last_interval_exact':[str(lo),str(hi)],'steps':steps}


if __name__=='__main__':
    out={'exp_K':'5/4','t':'9/41','star':check(star()),'2x3':check(grid(2,3)),
         '3x3':check(grid(3,3)),'3x4':check(grid(3,4))}
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    for k,row in list(out.items())[2:]:print(k,row['compressed_dimension'],row['steps'][-1])
