"""All-K restricted spectra and exact crossing certificates. No floating point eigenproblem."""
from pathlib import Path
from collections import Counter
import json
import numpy as np
import sympy as sp
from Modes171 import basis

def spectra(w,h):
    faces,edges,Q,S,H=basis(w,h)
    n=w*h
    D=len(H)
    ar=np.fromiter((x.bit_count()//2 for x in H),dtype=np.int32)
    assert all(x.bit_count()%2==0 for x in H)
    mat=np.zeros((D,n//2+1),dtype=np.int32)
    mat[np.arange(D),ar]=1
    a=1
    while a<D:
        r=mat.reshape(-1,2,a,mat.shape[1])
        p=r[:,0].copy()
        r[:,0]+=r[:,1]
        r[:,1]=p-r[:,1]
        a*=2
    vals=Counter(map(tuple,mat.tolist()))
    assert sum(vals.values())==D
    assert sum(m*k[0] for k,m in vals.items())==D
    for i in range(1,n//2+1):
        assert sum(m*k[i] for k,m in vals.items())==0
    print(w,h,D,len(vals),max(vals.values()),flush=True)
    out=dict(shape=[w,h],group_size=D,distinct=len(vals),max_mult=max(vals.values()))
    if n<=24:
        out.update(spectra=sorted(vals.items(),reverse=True))
    if w==h==4:
        x=sp.Symbol('x')
        P=[sum(a*x**j for j,a in enumerate(c)) for c in sorted(vals,reverse=True)]
        roots=[]
        for i in range(len(P)):
            for j in range(i+1,len(P)):
                d=sp.Poly(P[i]-P[j],x)
                fac=sp.factor(d.as_expr())
                while d.eval(0)==0:d=d.exquo(sp.Poly(x,x))
                while d.eval(1)==0:d=d.exquo(sp.Poly(x-1,x))
                if d.count_roots(0,1):
                    assert d.count_roots(0,1)==1
                    y=next(sp.N(z,28) for z in sp.polys.polytools.all_roots(d) if z.is_real and 0<z<1)
                    roots.append(dict(pair=(i,j),factor=str(fac),x=str(y),K=str(-sp.log(y)/4)))
        assert [r['pair'] for r in roots]==[(4,5),(4,7),(6,7)]
        out.update(crossings=roots)
        print(roots,flush=True)
    return out

if __name__=='__main__':
    rows=[spectra(*s) for s in [(2,2),(4,2),(4,4),(4,6),(4,8),(6,6)]]
    Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=1)+'\n')

