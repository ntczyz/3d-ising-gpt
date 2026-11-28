"""Certified radius-one/two pressure extrapolations, finite free pasts."""
from mpmath import iv
from WiredEndpoints18 import endpoint

iv.dps=42
K=iv.mpf('0.221654626')
q=iv.exp(2*K)
t=(q-1)/(q+1)
base=iv.log(2)+3*(iv.log((q+1)/2)-K)
scale=10**12
low,high=1557854029329,1557854029330
assert iv.mpf(low)/scale<q and q<iv.mpf(high)/scale
def scalar(a):
    return iv.mpf(a.numerator)/a.denominator
def pressure(r):
    result=base
    for d in (0,1):
        l=scalar(endpoint(r,d,False,low,scale))
        u=scalar(endpoint(r,d,False,high,scale))
        result+=iv.log(1+t*iv.mpf([l.a,u.b]))
    return result
if __name__=='__main__':
    p1,p2=pressure(1),pressure(2)
    raw=2*p2-p1
    shifted=3*p2-2*p1
    print('p1, p2',p1,p2)
    print('2p2-p1, 3p2-2p1',raw,shifted)
    assert shifted>iv.mpf('0.78026119')
    assert shifted-iv.mpf('0.77961851155')>iv.mpf('0.00064268')

