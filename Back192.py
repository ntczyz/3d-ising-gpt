"""Return from bivariate lattice-gas expansion to zero external field.
All operations are exact Taylor polynomial operations over the rationals.
"""
from math import comb
from fractions import Fraction as Q
from itertools import accumulate
from Gas192 import multiply
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent

def reciprocal(p):
    f=[1/Q(p[0])]
    for i in range(1,len(p)):
        f.append(-f[0]*sum(p[j]*f[i-j] for j in range(1,i+1)))
    return f

def compose(polys,x):
    L=len(x)
    xp=[[1]+[0]*(L-1)]
    for r in range(max(map(len,polys))-1):xp.append(multiply(x,xp[-1]))
    return [[sum(c*xp[j][i] for j,c in enumerate(pol)) for i in range(L)] for pol in polys]

def physical(rows,n):
    M=len(rows)-1
    a=reciprocal([2]+[comb(n,i) for i in range(1,M+1)])
    density=compose(rows,a)
    assert [sum(density[j][i-j] for j in range(i+1)) for i in range(M+1)]==[Q(1,2)]+[0]*M
    B=[[0]]
    for m in range(1,M+1):
        t=list(accumulate(rows[m]))
        assert len(t)==2*m+2 and t[-1]==0
        B.append([0]+[Q(t[i],i) for i in range(1,len(t)-1)])
    L=compose(B,a)
    T=[sum(j*L[j][i+1-j] for j in range(1,i+2)) for i in range(M)]
    u=[Q(4,n)*(T[i]+(T[i-1] if i else 0))-int(i==0) for i in range(M)]
    # v=4t/(1-t)^2
    t=compose([u],[4*i for i in range(M)])[0]
    assert all(not w if i%2==0 else w.denominator==1 for i,w in enumerate(t))
    return dict(v=list(map(str,u)),t=list(map(int,t)),rho_orders=M+1)

def build(name):
    d=json.loads((root/name).read_bytes())['density']
    old=json.loads((root/'CompactLong190.json').read_bytes())['rows']
    res={}
    for key,(_,rows) in d.items():
        n=int(key)
        out=physical(rows,n)
        expected=[l['values'][n-1] for l in old if l['degree']<len(out['t'])]
        assert out['t'][1::2]==expected
        res[key]=out
    return res

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    d=next((int(s) for s in sys.argv[1:] if s.isdigit()),6)
    res=build('AxisGas'+str(d)+'-192.json')
    print('return to zero field',{n:r['t'] for n,r in res.items()})
    out=root/('Back'+str(d)+'-192.json')
    data=(json.dumps(res,indent=2)+'\n').encode()
    if '--init' in sys.argv[1:] and not out.exists():out.write_bytes(data)
    if out.read_bytes()!=data:raise ValueError('physical jet mismatch')
