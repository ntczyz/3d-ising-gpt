"""Single-visit radial shells of the physical nearest-neighbour correlation.
y=s^2 for the vertical chain, x=horizontal activity squared.
The square lattice is counted by four quadrants less four boundary axes.
"""
from math import comb

def mul(A,B):
    assert len(A)==len(B)
    return [sum(A[i]*B[k-i] for i in range(k+1)) for k in range(len(A))]
def sub(A,B):
    return [a-b for a,b in zip(A,B)]
def divide(A,B):
    assert B[0]==1
    out=[]
    for k,v in enumerate(A):
        out.append(v-sum(B[i]*out[k-i] for i in range(1,k+1)))
    return out
def moment(j,n):
    if j in (0,1):
        return [1]+[0]*n
    return [sum(comb(j-1,i)**2*comb(j-2+k-i,k-i)
                for i in range(min(k,j-1)+1)) for k in range(n+1)]

def angle(n,axis=False):
    M=[]
    for j in (0,1,2):
        a=[0]*(n+1)
        for r in range(n+1):
            c=1 if axis else comb(2*r,r)
            for i,v in enumerate(moment(2*r+j,n-r)):
                a[r+i]+=c*v
        M.append(a)
    M[0][0]-=1
    return divide(M[1],sub(mul(M[1],M[1]),mul(M[0],M[2])))

def physical(n):
    diff=sub(angle(n+1,True),angle(n+1))
    return [int(i==0)+2*(diff[i+1]-diff[i]) for i in range(n+1)]

if __name__=='__main__':
    print(physical(16))
