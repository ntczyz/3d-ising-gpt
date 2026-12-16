"""Compute the first finite block in 3D directly by site ratios."""
from CheckField192 import pair,value
from Gas192 import fit
from fractions import Fraction as Q
import json,sys
from pathlib import Path
root=Path(__file__).resolve().parent

def build():
    assert __debug__
    old=json.loads((root/'Field192.json').read_bytes())['cubic']
    v=[pair(3,8,j) for j in range(29)]
    d=fit([x[-1] for x,y in v]);u=fit([y[-1] for x,y in v])
    assert all(i<=24 or c==0 for i,c in enumerate(d))
    assert u==[Q((i-24)*c,6) for i,c in enumerate(d)]
    for j,(x,y) in enumerate(v):
        for k,row in enumerate(old):
            assert x[k]==value(row['klog'],j)
            assert y[k]==value(row['bond'],j)
    U=[r['bond'] for r in old]+[u]
    assert all(value(p,1)==4*k*(-1)**k for k,p in enumerate(U,1))
    q=Q(391,609) # tanh K = 109/500
    result={}
    for z in (Q(1,2),Q(1,4),Q(1,8)):
        s=1+sum(value(p,1/q**2)*(z*q**6)**k for k,p in enumerate(U,1))
        err=4*z**9*(1+8*(1-z))/(1-z)**2
        result[str(z)]={'sum':str(s),'tail':str(err),'decimal':float(s)}
    return dict(klog8=d,bond8=u,positive_field=result)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    r=build()
    out=root/'Eight192.json'
    payload=(json.dumps(r,indent=2)+'\n').encode()
    if sys.argv[1:]==['--init'] and not out.exists():out.write_bytes(payload)
    if out.read_bytes()!=payload:raise ValueError('changed first block')
    print(r['bond8'],[(k,v['decimal'],v['tail']) for k,v in r['positive_field'].items()])
