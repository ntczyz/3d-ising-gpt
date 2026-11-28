"""Compare one- and two-time seam lower bounds using independent small tubes."""
from itertools import product
from math import cosh,exp,log,tanh
import numpy as np


def symmetric(K,n,edges):
    spins=np.array(list(product((-1,1), repeat=n)))
    field=sum(spins[:,i]*spins[:,j] for i,j in edges)
    transfer=np.exp(K*(spins@spins.T+(field[:,None]+field[None,:])/2))
    val,vec=np.linalg.eigh(transfer)
    vec=abs(vec[:,-1])
    return spins,transfer,val[-1],vec


def small_moments(K,n,edges,ports):
    spins,S,L,v=symmetric(K,n,edges)
    P=v[:,None]*S*v[None,:]/L
    s=spins[:,ports]
    prod=s[:,0]*s[:,1]
    return L,(v**2)@prod,s.T@P@s,prod@P@prod


def check(K):
    square=[(0,1),(1,2),(2,3),(3,0)]
    L,c,H,j=small_moments(K,4,square,[1,2])
    M,d,V,k=small_moments(K,2,[(0,1)],[0,1])
    t=tanh(K)
    first=1+t*t*c*d
    second=1+2*t*t*c*d+t*t*(H*V).sum()+t**4*j*k
    l1=L*M*cosh(K)**2*first
    l2=L*M*cosh(K)**2*second/first
    true=symmetric(K,6,square+[(4,5),(1,4),(2,5)])[2]
    assert l1<l2<true
    for name,r in [('one',l1),('two',l2),('full',true)]:
        print(name,r,(log(r)+5*log(cosh(K)))/6)
if __name__=='__main__':
    check(0.221654626)

def rigorous_packing(Kstr):
    # Without any eigenvector hypothesis this is a Rayleigh quotient for
    # D^(1/2) S D^(1/2), evaluated at D^(1/2) (v4 tensor v2).
    from collections import Counter
    from mpmath import iv
    iv.dps=60
    K=iv.mpf(Kstr)
    square=[(0,1),(1,2),(2,3),(3,0)]
    layer=square+[(4,5)]
    v4=symmetric(float(K.a),4,square)[3]
    v2=symmetric(float(K.a),2,[(0,1)])[3]
    trial=[int(round(x*10**9))*int(round(y*10**9)) for x in v4 for y in v2]
    assert min(trial)>0
    spins=list(product((-1,1),repeat=6))
    en=[sum(s[a]*s[b] for a,b in layer) for s in spins]
    seam=[s[1]*s[4]+s[2]*s[5] for s in spins]
    num,den=Counter(),Counter()
    for i,s in enumerate(spins):
        den[seam[i]]+=trial[i]**2
        for j,r in enumerate(spins):
            assert (en[i]+en[j])%2==0
            e=seam[i]+seam[j]+(en[i]+en[j])//2+sum(a*b for a,b in zip(s,r))
            num[e]+=trial[i]*trial[j]
    def val(bucket):
        return sum(w*iv.exp(K*k) for k,w in bucket.items())
    lower=val(num)/val(den)
    bulk=(iv.log(lower)+5*iv.log((iv.exp(K)+iv.exp(-K))/2))/6
    print('integer product trial, Rayleigh quotient',lower)
    print('corresponding bulk lower-bound expression',bulk)
if __name__=='__main__':
    rigorous_packing('0.221654626')
