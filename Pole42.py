"""Compare full transfer, exact one-spin Schur root and finite-return roots."""
from itertools import product
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq

def top(a):return eigh(a,subset_by_index=[len(a)-1,len(a)-1],eigvals_only=True)[0]
def compare(t):
    # Each transfer includes a normalized vertical kernel (1+t*s*s')/2
    # and horizontal factors (1+t*s_i*s_j); common constants cancel from ratios.
    edges=[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
    nbs=(0,2,4)
    vis=[0,2,3,4,5]; spins=np.array(list(product((1,-1),repeat=5)))
    Z=spins[:,[vis.index(j) for j in nbs]]
    up=np.prod(1+t*Z,axis=1);dn=np.prod(1-t*Z,axis=1)
    c=(up+dn)/2
    ell=(up-dn)/(up+dn)
    dv=np.prod([1+t*spins[:,vis.index(i)]*spins[:,vis.index(j)] for i,j in edges if 1 not in (i,j)],axis=0)
    K=np.array([[1.,t],[t,1.]]) # build positive square root in the spin basis below
    root=np.array([[1+np.sqrt(t),1-np.sqrt(t)],[1-np.sqrt(t),1+np.sqrt(t)]])/2
    V=np.array([[1.]])
    for _ in range(5):V=np.kron(V,root)
    P=(V*(dv*c))@V.T
    E=np.sqrt(t)*(V*(dv*c*ell))@V.T
    ridge=top(P)
    full=top(np.block([[P,E],[E,t*P]]))
    x=np.array(list(product((1,-1),repeat=6)))
    D=np.prod([1+t*x[:,i]*x[:,j] for i,j in edges],axis=0)
    original=np.kron(V,root)
    assert abs(top((original*D)@original.T)-full)<1e-12
    ps,U=eigh(P)
    EU=E@U
    def fixed(z,m):
        ratio=t*ps/z
        weight=(1-ratio**m)/(z-t*ps) if m is not None else 1/(z-t*ps)
        return top(P+(EU*weight)@EU.T)-z
    coeff=[]
    for m in [0,1,2,4,8,None]:
        rootval=ridge if m==0 else brentq(lambda z:fixed(z,m),ridge*(1-1e-13),full*1.01)
        coeff.append(rootval)
        if m is not None:
            assert full-rootval<=full*t**(m+1)*max(abs(ell))**2/(1-t)+1e-12
    assert abs(full-coeff[-1])<2e-12
    print(t, 'physical root',full,'relative deficits',[(full-x)/full for x in coeff])
if __name__=='__main__':
    for t in (7/32,1/2):compare(t)
