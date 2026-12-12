"""Four Pauli grades at exp(K)=5/4, t=9/41.
Direct positive inverse gates, signed contractions, and two spin eigensystems.
"""
import json
from pathlib import Path
import numpy as np
from Fold149Orbit import star,grid,quotient,propagate


def physical_T(n,edges):
    _,_,entry=quotient(n,edges,[tuple(range(n))])
    size=1<<n
    return np.asarray([[entry(i,j) for j in range(size)] for i in range(size)],dtype=object)


def mult_exact(x,n,edges):
    # Multiply on the left by T_int = diagonal * V_int * diagonal.
    size=1<<n
    D=[]
    for s in range(size):
        v=sum(((s>>a)^(s>>b))&1 for a,b in edges)
        D.append(4**v * 5**(len(edges)-v))
    d=np.array(D,dtype=object)[:,None]
    x=x*d
    for i in range(n):
        x=25*x+16*x[np.arange(size)^(1<<i),:]
    return x*d


def dual_return(matrix,S,F,B):
    size=len(matrix)
    complement=(size-1)^S
    perm=np.arange(size)^F^B
    chi=np.array([(-1)**((s&complement).bit_count()) for s in range(size)],dtype=object)
    return int((matrix*matrix[perm,:][:,perm]*chi[:,None]*chi[None,:]).sum())


def gates(n,edges):
    q=np.arange(1<<(2*n))
    def gate(mask,flip,c,d):
        idx=q[mask & (q<(q^flip))]
        return idx,idx^flip,c,d
    H=[gate((((q>>(n+i))^(q>>(n+j)))&1)==1,(1<<i)^(1<<j),41/40,9/40)
       for i,j in edges]
    V=[gate(((q>>i)&1)==1,1<<(n+i),881/369,800/369) for i in range(n)]
    return H+V+H


def numerical_slopes(n,edges,seeds,steps,B):
    v=np.zeros(1<<(2*n))
    v[seeds]=1
    ops=gates(n,edges)
    # Each grade gets its own normalizer, avoiding overflow or underflow.
    full=(1<<n)-1
    code=lambda a: ((a&full).bit_count()&1, (((a&full)&(a>>n)).bit_count()+
                      (a>>n).bit_count()+((a&full)&B).bit_count())&1)
    members={code(a):[] for a in seeds}
    for a in range(len(v)):members[code(a)].append(a)
    groups=[np.array(g) for g in members.values()]
    snapshots={}
    for i in range(1,steps+1):
        old=v[seeds].copy()
        for a,b,c,d in ops:
            x,y=v[a],v[b]
            v[a]=c*x+d*y
            v[b]=c*y+d*x
        ratios=v[seeds]/old
        if i in (1,2,4,8,16,32,64,steps):
            snapshots[i]=ratios.tolist()
        for g in groups:v[g]/=v[g].max()
    assert np.isfinite(ratios).all()
    return snapshots


def check(data,exact_steps=3,long_steps=96):
    n,E,B,_=data
    size=1<<n
    black=[i for i in range(n) if B>>i&1]
    white=[i for i in range(n) if not B>>i&1]
    b=black[0]
    w=next(j if i==b else i for i,j in E if b in (i,j))
    seeds=[1<<b,1<<w,(1<<b)|(1<<w),(1<<white[0])|(1<<white[1])]
    labels=['black_site','white_site','single_bond','two_white_sites']
    grades=[]
    for a in seeds:
        p=a.bit_count()&1
        q=(a&B).bit_count()&1
        grades.append((p,q))
    assert len(set(grades))==4
    # Exact nonnegative diagonal entries, scaled to integers by C^k.
    C=40**(2*len(E))*369**n
    den=20**len(E)*41**n
    v=[int(a in seeds) for a in range(size**2)]
    X=np.eye(size,dtype=object)
    integer=[]
    for k in range(1,exact_steps+1):
        v=propagate(v,n,E)
        X=mult_exact(X,n,E)
        row=[]
        for a in seeds:
            s=dual_return(X,a,0,B)
            assert size*v[a]==4**(k*len(E))*s
            row.append(str(v[a]))
        integer.append(row)
    T0=physical_T(n,E)
    assert np.array_equal(mult_exact(np.eye(size,dtype=object),n,E),T0)
    T=np.array(T0,dtype=float)/float(den)
    # Representative x has most significant spin 0, conjugate state is bitwise complement.
    same=T[:size//2,:size//2]
    reverse=T[:size//2,::-1][:,:size//2]
    even=np.linalg.eigvalsh(same+reverse)[::-1]
    odd=np.linalg.eigvalsh(same-reverse)[::-1]
    assert even[-1]>0 and odd[-1]>0
    assert even[0]*even[1]>odd[0]*odd[1]
    rates=[]
    name=[]
    for p,q in grades:
        if (n+p)%2:
            prod=even[0]*odd[0]
            name.append('even0*odd0')
        elif (B.bit_count()+q)%2:
            prod=even[0]*even[1]
            name.append('even0*even1')
        else:
            prod=even[0]**2
            name.append('even0^2')
        rates.append(prod/(9/41)**n)
    slopes=numerical_slopes(n,E,seeds,long_steps,B)
    err=max(abs(a/b-1) for a,b in zip(slopes[long_steps],rates))
    assert err<1e-9,(err,slopes[long_steps],rates)
    return {'n':n,'black_sites':black,'edges':E,'seeds':labels,'codes':grades,
            'return_denominator_base':str(C),'integer_return_numerators':integer,
            'spin_even_top_two':even[:2].tolist(),'spin_odd_top_two':odd[:2].tolist(),
            'predicted_product':name,'predicted_rates':rates,
            'positive_gate_ratios':slopes,'final_max_relative_error':err}


if __name__=='__main__':
    plus=(5,[(0,i) for i in range(1,5)],1,None)
    out={'exp_K':'5/4','t':'9/41'}
    for label,g in [('star',star()),('plus',plus),('2x4',grid(2,4))]:
        out[label]=check(g,long_steps=128 if label=="2x4" else 1200)
        h=out[label]
        print(label,h['predicted_product'],h['predicted_rates'],h['final_max_relative_error'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
