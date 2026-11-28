"""3-by-3-by-N free tube. Independent Walsh-column tensor and physical transfer."""
from fractions import Fraction
from itertools import product
import numpy as np
from mpmath import iv

K = 0.221654626
spins = np.array(list(product((1,-1),repeat=9)), dtype=np.int64).reshape(-1,3,3)
columns = np.array(list(product((1,-1),repeat=6)), dtype=np.int64).reshape(-1,2,3)
mid = np.array(list(product((1,-1),repeat=3)), dtype=np.int64)
sectors = [(a,b) for a,b in product((0,1),repeat=2)]
chi = np.array([(mid[:,0]*mid[:,1])**a*(mid[:,1]*mid[:,2])**b for a,b in sectors])
physical = np.stack((columns[:,0,None,:]*mid, np.broadcast_to(mid,(64,8,3)),
                     columns[:,1,None,:]*mid),axis=2).reshape(64,8,9)
flat = spins.reshape(512,9)
intra = (spins[:,:-1]*spins[:,1:]).sum((1,2))+(spins[:,:,:-1]*spins[:,:,1:]).sum((1,2))
energy = intra[:,None]+flat@flat.T
agree = (21+energy)//2


def tensor(k):
    v = np.exp(k*columns.sum((1,2)))
    rungs = k*(1+(columns[:,:,1:]*columns[:,:,:-1]).sum(1))
    rails = k*(1+(columns[:,None]*columns[None,:]).sum(2))
    out = np.empty((64,4,64,4))
    for p,(p0,p1) in enumerate(sectors):
        for q,(q0,q1) in enumerate(sectors):
            rung = np.where((p0^q0,p1^q1),np.sinh(rungs),np.cosh(rungs)).prod(1)
            rail = np.where((q0,q0^q1,q1),np.sinh(rails),np.cosh(rails)).prod(2)
            out[:,p,:,q] = 8*(v*rung)[:,None]*rail
    return out.reshape(256,256)


def main():
    h = tuple(flat[i].tobytes() for i in range(512))
    lookup = {x:i for i,x in enumerate(h)}
    idx = np.array([[lookup[s.tobytes()] for s in slab] for slab in physical])
    # At exp(K)=2 multiply physical entries by 2^21 (integer); raw Walsh
    # multiplication is 8 times the change of basis. At this K, all cosh
    # and sinh entries become integers after multiplying by 16.
    ints = np.left_shift(np.int64(1), energy + 21)
    rotated = np.einsum('pi,aibj,qj->apbq',chi,ints[idx[:,:,None,None],idx[None,None,:,:]],chi).reshape(256,256)
    hs = 1+(columns[:,:,1:]*columns[:,:,:-1]).sum(1)
    ls = 1+(columns[:,None]*columns[None,:]).sum(2)
    factor = np.left_shift(np.int64(1),7+columns.sum((1,2)))
    def integral_local(h, occupied):
        return np.where(occupied,np.where(h==3,63,12*np.sign(h)),np.where(h==3,65,20))
    for p,(a,b) in enumerate(sectors):
        for q,(c,d) in enumerate(sectors):
            expected = (factor*integral_local(hs,(a^c,b^d)).prod(1))[:,None]
            actual = rotated.reshape(64,4,64,4)[:,p,:,q]
            assert np.array_equal(actual,expected*integral_local(ls,(c,c^d,d)).prod(2))
    v = np.exp(K*energy)
    root = np.max(np.linalg.eigvals(tensor(K)).real)
    y = np.ones(512)
    for _ in range(60):
        y=v@y
        y/=y.max()
    w = np.rint(10**12*y).astype(np.int64)
    # Exact Collatz bounds for the positive aligned-edge transfer at exp(2K).
    # exp endpoints and the final log evaluation use outward interval arithmetic.
    iv.dps=40
    ki=iv.mpf('0.221654626')
    x=iv.exp(2*ki)
    den=10**13
    num=int(float(x.a)*den)
    assert iv.mpf(num)/den < x and x < iv.mpf(num+1)/den
    hist=[[int(w[agree[i]==j].sum()) for j in range(22)] for i in range(512)]
    def bound(n,fn):
        basis=[n**j*den**(21-j) for j in range(22)]
        return fn(Fraction(sum(a*b for a,b in zip(row,basis)),int(w[i])*den**21)
                  for i,row in enumerate(hist))
    a,b=bound(num,min),bound(num+1,max)
    lam=iv.mpf([iv.mpf(a.numerator)/a.denominator,iv.mpf(b.numerator)/b.denominator])*iv.exp(-21*ki)
    bulk=iv.log(lam)/9 + (iv.log((iv.exp(ki)+iv.exp(-ki))/2)*2/3)
    print('symbolic-sector kernel checked at exp(K)=2; floating root',root)
    print('physical root enclosure',lam)
    print('tube packing pressure lower-bound value',bulk)


if __name__ == '__main__':
    main()

