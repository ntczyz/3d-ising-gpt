"""Exact high-temperature coefficients for an arbitrary separation.
Run: python -X utf8 Evaluate188.py 100 --radius 5
All coefficients are integers. This is a finite jet, not an error estimate.
"""
import argparse
from math import comb
import json
from pathlib import Path

def read(name):
    return json.loads(Path(__file__).with_name(name+'188.json').read_bytes())
def expand(w,n):
    return sum(z*comb(n,i) for i,z in enumerate(w))

def H(R,n):
    # Single shell of the aligned-bond covariance.
    def central(i): return comb(2*i,i)
    def h(d):return comb(n+d,d)
    return sum((4*central(i)*(4*central(R-i-1)-central(R-i))-2*int(i==R-1))*
               (h(2*R)-h(2*i+1)) for i in range(R))

def J(k,n):
    return (4*(H(k+1,n+2)-2*H(k+1,n+1)+H(k+1,n))+
              8*H(k,n+2)+8*comb(n+1+2*k,2*k))

def Jzero(k):
    return (144*k+160)*4**k-(192*k+128)*comb(2*k,k)-32*k-16

def evaluate(n,radius=None):
    if n<0: raise ValueError('nonnegative distance required')
    rows=read('Check')['newton']+[read('Long')['newton6']]
    jet=[expand(w,n) for w in rows]
    q=168*n*n+568*n+776
    qq=expand(read('Next')['bulk_Newton'],n)
    for j,c in enumerate((24,q,qq)):
        r=n+4+j
        if r<len(jet):
            jet[r]+=c
    out=dict(n=n,variable='t=tanh(K)',definition='c_n=sum_r A_r(n) t^(2n+2r)',
        A_0_to_6=jet,first_omitted_power=2*n+14,
        four_point_band=dict(powers_in_c_n=[4*n+8,4*n+10,4*n+12],
                             coefficients=[24,q,qq]))
    if radius is not None:
        if radius<1:raise ValueError('positive radius required')
        out['partial_contributions']=dict(R=radius,H_R_n=H(radius,n),
            k=radius,J_k_n=J(radius,n),J_k_0=Jzero(radius))
    return out

def selftest():
    exact=[read('Cross')['three_dimensional']['runs']['bulk']['c0']]+read('Long')['M']
    for n,z in enumerate(exact):
        assert evaluate(n)['A_0_to_6']==z
    for k in range(1,51):
        assert J(k,0)==Jzero(k)
        assert H(k,1)==4*(4**k-comb(2*k,k))-2
    for k,d in read('Cross')['planar'].items():
        assert [J(int(k),n) for n in range(9)]==d['by_n']

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int,help='nonnegative integer separation')
    parser.add_argument('--radius',type=int,help='also compute the single-shell increments H_R and J_R')
    parser.add_argument('--test',action='store_true',help='also match the stored independent checks')
    args=parser.parse_args()
    if args.test:
        if not __debug__:raise ValueError('assertions required for self-test')
        selftest()
    if args.n<0 or (args.radius is not None and args.radius<1):
        parser.error('n must be nonnegative, radius must be positive')
    print(json.dumps(evaluate(args.n,args.radius),indent=2))
