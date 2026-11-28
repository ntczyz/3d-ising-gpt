"""Exact finite-field rank tests on the free-boundary Krylov space and all D4 inputs."""
import numpy as np
from Return34 import ORB,orbit,entry
P=1009
def pivots(mat):
    a=mat.copy()%P
    i=0;chosen=[]
    for j in range(a.shape[1]):
        rows=np.flatnonzero(a[i:,j])
        if len(rows)==0:continue
        k=i+rows[0];a[[i,k]]=a[[k,i]]
        a[i]=a[i]*pow(int(a[i,j]),-1,P)%P
        v=a[:,j].copy();v[i]=0;a=(a-v[:,None]*a[i])%P
        chosen.append(j);i+=1
        if i==len(a):break
    return chosen
def run(num,den):
    t=num*pow(den,-1,P)%P
    A=np.array([[sum(c*pow(t,k,P) for k,c in enumerate(entry(s,r)))%P for r in ORB] for s in ORB])
    K=[np.eye(51,dtype='int64')[:,0]]
    for _ in range(50):K.append(A@K[-1]%P)
    K=np.array(K).T
    ports=[s for s in ORB if any((v&~63)==0 for v in orbit(s))]
    O=np.eye(51,dtype='int64')[[ORB.index(s) for s in ports]]
    stack=[];B=O
    for d in range(1,8):
        stack.extend(B);B=B@A%P
        Z=np.array(stack)
        print(d,len(pivots(Z)),len(pivots(Z@K%P)))
    return ports,K,A,O
if __name__=='__main__':
    ports,*_=run(7,32);print(ports)
