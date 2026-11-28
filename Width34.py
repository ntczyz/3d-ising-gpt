"""Oriented width-four to width-five sewing and the odd checkerboard pair block."""
import numpy as np
import sympy as sp
from Pair32 import reps_orbits,exponent

quart=[(17,18,29,30),(65,66,125,126),(81,82,93,94),(68,72,116,120),(69,74,117,122),
       (77,78,113,114),(209,210,221,222),(273,285,289,301),(97,98,109,110),(70,73,118,121)]
def sew(x,y):
    old=x%256
    return (exponent(old,y%256,4)+exponent(x//256,y//256,1)
            +((old//64)^(x//256)).bit_count())

def cp_mod(M,p):
    n=len(M)
    assert n<p
    power=np.identity(n,dtype=np.int64); traces=[0]; coeff=[1]
    for k in range(1,n+1):
        power=power@M%p
        traces.append(int(np.trace(power))%p)
        coeff.append(-sum(coeff[j]*traces[k-j] for j in range(k))*pow(k,-1,p)%p)
    return coeff

def blocks(p,q=None):
    if q is None: q=pow(2,-1,p)
    qh=int(sp.sqrt_mod(q,p)); im=int(sp.sqrt_mod(-1,p))
    O=reps_orbits(5); R=list(O)
    keys={x:i for i,x in enumerate(R) for x in O[x]}
    bar=np.array([keys[r^409] for r in R])
    side={keys[x] for row in quart[:5] for x in row}
    kept=np.array([i for i,j in enumerate(bar) if i in side or j not in side and i<j])
    assert len(R)==152 and len(kept)==76 and np.all(bar[bar]==np.arange(152))
    qpow=[pow(q,k,p) for k in range(24)]
    M=np.array([[sum(qpow[sew(x,r)] for x in O[j])%p for j in R] for r in R],dtype=np.int64)
    a=np.array([((-1)**r.bit_count())*pow(qh,13-2*sew(r,r),p)%p for r in R],dtype=np.int64)
    assert np.all((a*a[bar])%p==p-1)
    J=np.zeros_like(M)
    J[np.arange(len(R)),bar]=a
    C=pow(q,13,p)*pow((1-q*q)%p,10,p)%p
    assert np.array_equal(M@J@M%p,C*J%p)
    out=[]
    for e in (im,-im):
        # E extends v to both checkerboard partners in the e-eigenspace.
        E=np.zeros((len(R),len(kept)),dtype=np.int64)
        E[kept,np.arange(len(kept))]=1
        E[bar[kept],np.arange(len(kept))]=[e*pow(int(ai),-1,p)%p for ai in a[kept]]
        I=np.identity(len(R),dtype=np.int64)
        B=((I[kept]+pow(e,-1,p)*J[kept])%p)@(M@E%p)%p
        assert np.array_equal((M@E-J@M@J@E)%p,(E@B)%p)
        out.append(B)
    pos={R[i]:k for k,i in enumerate(kept)}
    dep={pos[t[-1]] for t in quart[:5]}
    free=[j for j in range(76) if j not in dep]
    prolong=np.identity(76,dtype=np.int64)[:,free]
    for a,b,c,d in quart[:5]:
        prolong[pos[d]]= -prolong[pos[a]]+prolong[pos[b]]+prolong[pos[c]]
    reduced=[]
    for B in out:
        BR=(B@prolong)[free]%p
        assert np.array_equal((B@prolong)%p,(prolong@BR)%p)
        reduced.append(BR)
    return M,out,C,reduced

if __name__=='__main__':
    x=sp.Symbol('x')
    for p in (1009,1201):
        M,(bp,bm),C,(fp,fm)=blocks(p)
        a,b=cp_mod(bp,p),cp_mod(bm,p)
        assert a==b
        f=sp.Poly.from_list(a,x,modulus=p)
        print(p,'full',[(g.degree(),n) for g,n in f.factor_list()[1]],'free',[(g.degree(),n) for g,n in sp.Poly.from_list(cp_mod(fp,p),x,modulus=p).factor_list()[1]],flush=True)

# Return the squared Hankel-recursion pair polynomial from the free sequence.
def free_polynomial(q,p):
    n=1024
    D=np.array([pow(q,sew(x,x),p) for x in range(n)],dtype=np.int64)
    v=np.ones(n,dtype=np.int64); seq=[]
    for _ in range(284):
        v=v*D%p
        seq.append(int(v.sum())%p)
        for i in range(10):
            v=v.reshape(-1,2,1<<i)
            v=((v+q*v[:,::-1,:])%p).reshape(-1)
    a=[1]; b=[1]; l=0; m=1; prev=1
    for i in range(len(seq)):
        d=sum(z*seq[i-j] for j,z in enumerate(a) if i>=j)%p
        if not d:
            m+=1;continue
        old=a[:]; cf=d*pow(prev,-1,p)%p
        a+= [0]*max(0,len(b)+m-len(a))
        for j,z in enumerate(b):a[j+m]=(a[j+m]-cf*z)%p
        if 2*l<=i: l=i+1-l;b=old;prev=d;m=1
        else: m+=1
    if l!=142:return None
    from math import comb
    rem=list(reversed(a)); poly=[0]*72
    c=pow(q,13,p)*pow((1-q*q)%p,10,p)%p
    for k in range(71,-1,-1):
        z=rem[71+k];poly[k]=z
        for j in range(k+1):
            i=71+k-2*j;rem[i]=(rem[i]-z*comb(k,j)*pow(c,j,p))%p
    assert not any(rem)
    return np.array(poly,dtype=np.int64)

def irreducible71(co,p):
    if any(sum(int(c)*pow(x,i,p) for i,c in enumerate(co))%p==0 for x in range(p)):return False
    # degree 71 is prime, so one Frobenius cycle and no base-field roots suffice.
    def mod_mul(a,b):
        v=np.convolve(a,b)%p
        for i in range(v.size-1,70,-1):
            if v[i]:v[i-71:i]=(v[i-71:i]-v[i]*co[:71])%p
        return v[:71]
    x=np.zeros(71,dtype=np.int64);x[1]=1
    one=np.zeros_like(x);one[0]=1
    f=x.copy()
    for _ in range(71):
        a=one.copy();g=f.copy();e=p
        while e:
            if e%2:a=mod_mul(a,g)
            g=mod_mul(g,g);e//=2
        f=a
    return np.array_equal(f,x)

if __name__=='__main__':
    for q,p in [(47,97),(4,101)]:
        _,_,_,(bp,bm)=blocks(p,q)
        co=cp_mod(bp,p)
        assert co==cp_mod(bm,p)
        assert co==free_polynomial(q,p)[::-1].tolist()
        factors=sp.Poly.from_list(co,sp.Symbol('x'),modulus=p).factor_list()[1]
        print('rational q=300/479 mod',p,[(f.degree(),n) for f,n in factors])
