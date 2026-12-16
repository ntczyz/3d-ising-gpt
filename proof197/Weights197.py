"""Exact triangular weights from the logarithmic variable, with an
independent rational check through the defining series equation."""
from fractions import Fraction as F
from pathlib import Path
import json,sys
here=Path(__file__).resolve().parent
def matrix(d):
    W=[[F(i==0) for i in range(d+2)]]
    for n in range(d):
        a=W[-1]
        b=[F(0)]+[(k*a[k-1]+(32*n-2*k)*a[k]+k*a[k+1])/(32*(n+1))
                  for k in range(1,n+2)]
        b += [F(0)]*(d+2-len(b))
        assert min(b)>=0 and b[n+1]==F(1,32**(n+1))
        assert sum(b)==F(1,32*(n+1))
        W.append(b)
    # Coefficients of (32+L)z^k=L z^(k-1), instead of differentiation.
    for k in range(1,d+1):
        for n in range(k,d+1):
            assert 32*W[n][k]==sum((W[n-i][k-1]-W[n-i][k])/i for i in range(1,n+1))
    return W

def make():
    W=matrix(32)
    A=json.loads((here.parent/'proof196/Cubic196.json').read_bytes())['input']
    x=F(391,609)**2
    ans=F(1);data=[]
    for n in range(1,9):
        # The round 196 input array is for 1-G, hence the minus sign.
        coeff=[-sum(W[n][k]*row[j] for k,row in enumerate(A[:n],1) if j<len(row))
               for j in range(3*n+1)]
        b=sum(v*x**j for j,v in enumerate(coeff))
        ans+=b
        data.append(dict(n=n,weights=list(map(str,W[n][1:n+1])),
                   polynomial=list(map(str,coeff)),term=str(b),test_sum=float(ans)))
    return dict(test_t='109/500',verified_order=32,rows=data)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    r=make()
    p=here/'Weights197.json'
    result=(json.dumps(r,indent=2)+'\n').encode()
    if sys.argv[1:]==['--init']:
        with p.open('xb') as f:f.write(result)
    if p.read_bytes()!=result:raise ValueError('data changed')
    print('validated orders through',r['verified_order'],'using both coefficient equations')
