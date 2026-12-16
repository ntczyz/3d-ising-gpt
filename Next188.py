"""Evaluate whole finite differences before extracting coefficients.
Unlike separately tabulating far positive distances, this keeps the signed
integer vectors much smaller. All compiled operations use checked bounds.
"""
import json
from math import comb
from pathlib import Path
from hashlib import sha256
from time import perf_counter
import numpy as np
from Fast188 import layer,up,divide,dot,mul,div,minus
from Shell188 import diamond
from Neighborhood188 import bit_graph
from Cross188 import J

def calc(points,last=5):
    order=2*(6+last)
    edge,edges=bit_graph(points)
    cols=1<<(len(points)-1)
    pop=np.array([i.bit_count()+i.bit_count()%2 for i in range(cols)],dtype=np.int32)
    e=np.array([k>>1 for k in edges],dtype=np.int64)
    v=np.zeros((order+1,cols),dtype=np.int64)
    v[0,0]=1
    for i in range(order//2+2):
        left=layer(v,e)
        alpha=left[:,0].copy()
        w=divide(up(left,pop),alpha)
        if np.array_equal(v[2:],w[:-2]):break
        v[2:]=w[:-2]
    else:
        raise AssertionError("unstable Perron jet")
    Z=dot(left,v)
    ZZ=mul(Z,Z)
    E=edge>>1
    B=dot(left,v,E)
    h=minus(v[:,np.arange(cols)^E].copy(),v,v[:,E].copy())
    import Wide188 as wide
    h=wide.pack(h)
    w=wide.pack(w)
    alpha=wide.pack(alpha)
    peak=0
    def Q(x):
        return wide.step(x,e,pop,w,alpha)
    def sub(x):
        nonlocal peak
        z=wide.difference(x,Q(x))
        for j in reversed(range(wide.N)):
            if z[:,:,j].any():
                peak=max(peak,j+1)
                break
        return z
    result=[]
    for n in range(last+1):
        if n:h=Q(h)
        for _ in range(2 if n else 13):
            h=sub(h)
        d=mul(Z,wide.wide_dot(left,h,E))
        f=mul(B,wide.wide_dot(left,h))
        s=div([p-q for p,q in zip(d,f)],ZZ)
        assert not any(s[1::2])
        k=2*n+13
        q=lambda j:168*j**2+568*j+776
        assert not any(s[:2*n+8])
        assert s[2*n+8]==24
        assert s[2*n+10]==q(n)-k*24
        raw=s[2*n+12]
        actual=raw+k*q(n+1)-comb(k,2)*24
        result.append(dict(n=n,k=k,D=raw,Q22=actual,limbs_used=peak))
        print('n',n,'Q22',actual,'limbs used',peak,flush=True)
    return result

def check_all():
    from Check188 import D,eval_newton
    from Wide188 import test as limb_test
    limb_test()
    frozen=json.loads(Path('Cross188.json').read_bytes())
    per=frozen['planar']['2']['per_point']
    base=diamond(2)
    computed={}
    start=perf_counter()
    for point in [None,(-3,0),(-2,1)]:
        points=base if point is None else base|{point}
        print('shape',point,flush=True)
        info=calc(points,5)
        col=[z['Q22'] for z in info]
        assert D(col,5)==0
        key=str([point] if point else [])
        assert col[0]==frozen['three_dimensional']['runs'][key]['Q22']
        if point is None:
            reference=col
        else:
            expected=per['3,0' if point==(-3,0) else '2,1']['m_in_0_to_last_plus_3'][3:9]
            assert [x-y for x,y in zip(col,reference)]==expected
        computed[key]=info
        print('seconds',round(perf_counter()-start,2),flush=True)
    total=[v+J(2,n) for n,v in enumerate(reference)]
    assert total[0]==frozen['three_dimensional']['runs']['bulk']['Q22']
    def fit(v):
        w=[D(v,j)*(-1)**j for j in range(5)]
        assert eval_newton(w,5)==v[5]
        return w
    result=dict(runs=computed, inner_Newton=fit(reference),
          bulk_via_outer=total,bulk_Newton=fit(total),checks_limb_products=2500)
    print('bulk Q22:',total,'Newton:',result['bulk_Newton'])
    raw=(json.dumps(result,indent=1)+'\n').encode()
    path=Path('Next188.json')
    if path.exists() and path.read_bytes()!=raw:raise ValueError('different checked result')
    path.write_bytes(raw)
    print('sha256',sha256(raw).hexdigest())

if __name__=='__main__':
    if not __debug__:raise ValueError("assertions required")
    check_all()
