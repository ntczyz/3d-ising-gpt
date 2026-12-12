"""Integer checks of the channel recurrences and Perron brackets.
Only the trial vector and the displayed residual summary use floating point.
"""
import os
for var in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:
    os.environ[var]='1'
import json,math
import numpy as np
from pathlib import Path
from fractions import Fraction

def tensor(M,n):
    T=np.array([[1]],dtype=object)
    for _ in range(n):T=np.kron(T,M)
    return T

def bits(i,n):return tuple(1-2*((i>>j)&1) for j in reversed(range(n)))

def check(w,h,q,sites):
    n=w*h
    assert n>=3
    t=(q*q-1)/(q*q+1)
    a,b=t.numerator,t.denominator
    r,s=b+a,b-a
    order=sites+[i for i in range(n) if i not in sites]
    E=[]
    for i in range(n):
        if i%w+1<w:E.append((i,i+1))
        if i+w<n:E.append((i,i+w))
    E=[(order.index(i),order.index(j)) for i,j in E]
    D=(2*b)**n*b**len(E)
    sigma=[bits(i,n) for i in range(1<<n)]
    U=np.array([math.prod(b+a*spin[x]*spin[y] for x,y in E) for spin in sigma],dtype=object)
    V=np.array([[r,s],[s,r]],dtype=object)
    v0=tensor(V,n-2)
    P=tuple(v0*raw for raw in np.split(U,4))
    size=1<<(n-2)
    L=[r*r*A+s*s*A[::-1] for A in P[:2]]
    B=[r*s*(A+A[::-1]) for A in P[:2]]
    assert all(np.array_equal(A,A[::-1]) for A in B)
    T=tensor(V,n)*U
    # Signed trajectory test for the ordered product B A, independently of the Perron state.
    rng=np.random.default_rng(431+n)
    init=rng.integers(-7,8,1<<n).astype(object)
    x=T@init
    y=T@x
    A,C=tuple(tensor(V,n-1)*raw for raw in np.split(U,2))
    J=2*size
    ordered=r*((A+C)@x[:J])-(r*r-s*s)*(C@(A@init[:J]))
    assert np.array_equal(ordered,y[:J])
    wrong=r*((A+C)@x[:J])-(r*r-s*s)*(A@(C@init[:J]))
    assert not np.array_equal(wrong,y[:J])
    # Only k x k systems, k=2^(n-3), not the full eigensystem.
    k=size//2
    eye=np.eye(k)
    class Below(Exception):pass
    def one(M,N):
        return [np.array(M[i:i+k,j:j+k]/float(D),dtype=float)
                for i in (0,k) for j in (0,k)] + [
                np.array(N[:k,j:j+k]/float(D),dtype=float) for j in (0,k)]
    parts=[one(L[j],B[j]) for j in range(2)]
    def evaluate(z):
        out=[]
        maps=[]
        for A,X,Y,F,I,J1 in parts:
            try:
                # Positivity of the inverse is tested on the all-ones vector.
                a=np.linalg.solve(z*eye-A,eye)
                if np.min(a.sum(axis=1))<=0:raise Below
                ax=a@X
                c=np.linalg.solve(z*eye-F-Y@ax,eye)
                if np.min(c.sum(axis=1))<=0:raise Below
                bot=c@(eye[::-1]+Y@a)
                top=a+ax@bot
                out.append(I@top+J1@bot)
                maps.append((top,bot))
            except np.linalg.LinAlgError:raise Below
        vals,vecs=np.linalg.eig(out[1]@out[0])
        col=np.argmax(vals.real)
        return float(vals[col].real),np.abs(vecs[:,col].real),out,maps
    bound=max(float(x/D) for x in T.sum(axis=1))
    bottom,top=0.,bound*1.0001
    for _ in range(51):
        z=(bottom+top)*.5
        try:above=evaluate(z)[0]<1
        except Below:above=False
        if above:top=z
        else:bottom=z
    z=top
    value,x,K,maps=evaluate(z)
    y=K[0]@x
    u=np.concatenate([op@x for op in maps[0]])
    v=np.concatenate([op@y for op in maps[1]])
    err=float(np.max(np.abs(K[1]@y-x))/np.max(x))
    assert err<1e-9
    vmax=max(np.max(u),np.max(v))
    u/=vmax
    v/=vmax
    # These integer, positive vectors and exact component ratios alone certify the bracket.
    m=np.array([int(round(float(c)*2**49)) for c in np.r_[u,v,v[::-1],u[::-1]]],dtype=object)
    assert min(m)>0
    act=T@m
    total=np.r_[L[0]@m[:size]+B[1]@m[size:2*size],B[0]@m[:size]+L[1]@m[size:2*size]]
    assert np.array_equal(total,act[:2*size])
    assert np.array_equal(act,act[::-1])
    ratios=[Fraction(numer,D*den) for numer,den in zip(act,m)]
    lo,hi=min(ratios),max(ratios)
    assert hi-lo < Fraction(1,10**9)
    # Both diagonal blocks pass the strict supersolution test already at the lower endpoint.
    for j in range(2):
        mj=m[j*size:(j+1)*size]
        assert all(c*lo.denominator<d*D*lo.numerator for c,d in zip(L[j]@mj,mj))
    return dict(grid=[w,h],selected=sites,q=str(q),t=str(t),K=math.log(float(q)),edges=len(E),
                full=4*size,kept=size,feedback=size//2,max_solve_order=size//2,z_lower=str(lo),z_upper=str(hi),
                z=float(lo),alpha=float(lo*((q+1/q)/2)**len(E)),
                diameter=float(hi-lo),cycle_relative_residual=err,
                signed_second_order=True,opposite_order_fails=True,
                positive_first_half=list(m[:2*size]))

if __name__=="__main__":
    result=[]
    for w,h in [(3,1),(2,2),(2,3),(2,4),(3,3),(2,5)]:
        for q in ([Fraction(11,10),Fraction(2349,1882),Fraction(3,2)] if w*h<=6 else [Fraction(2349,1882)]):
            for sites in [[0,1],[0,w*h-1]]:
                item=check(w,h,q,sites)
                other=next((r for r in result if r['grid']==[w,h] and r['q']==str(q)),None)
                if other:
                    assert Fraction(item['z_lower'])<=Fraction(other['z_upper'])
                    assert Fraction(other['z_lower'])<=Fraction(item['z_upper'])
                print(item['grid'],sites,item['q'],item['z'],item['alpha'],item['diameter'])
                result.append(item)
    Path('Single154Check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')

