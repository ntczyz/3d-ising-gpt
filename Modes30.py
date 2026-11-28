"""Finite numerical check of the left-coordinate mode and second-step residual."""
from itertools import product
import numpy as np

K = 0.221654626
def block(n, edges):
    x = np.array(list(product((-1,1),repeat=n)))
    d = np.exp(K*sum(x[:,i]*x[:,j] for i,j in edges))
    t = d[:,None]*np.exp(K*x@x.T)
    vals, basis=np.linalg.eigh(t*np.sqrt(d[None,:]/d[:,None]))
    return x,t,vals[-1],abs(basis[:,-1])/np.sqrt(d)

x,t4,r4,l4=block(4,[(0,1),(1,2),(2,3),(3,0)])
y,t2,r2,l2=block(2,[(0,1)])
seam=np.exp(K*(np.outer(x[:,1],y[:,0])+np.outer(x[:,2],y[:,1]))).ravel()
t6=seam[:,None]*np.kron(t4,t2)
ell=np.kron(l4,l2)
modes=[]
for u,v in [(np.ones(16),np.ones(4)),(x[:,1],y[:,0]),(x[:,2],y[:,1]),
            (x[:,1]*x[:,2],y[:,0]*y[:,1])]:
    modes.append(np.kron((l4*u)@t4,(l2*v)@t2))
modes=np.array(modes).T
for step in (1,2):
    z=ell@np.linalg.matrix_power(t6,step)
    fit=modes@np.linalg.lstsq(modes,z,rcond=None)[0]
    print(step,'relative least-squares residual',np.linalg.norm(z-fit)/np.linalg.norm(z))
q=((ell@t6)/ell/(r4*r2*np.cosh(K)**2)).reshape(16,4)
print('x1 y5 coefficient',np.mean(q*np.outer(x[:,0],y[:,0])))
