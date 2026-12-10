"""Directional coefficients by finite open boxes with independently tagged edges."""
from fractions import Fraction
from itertools import product
import numpy as np


def directional_boxes(a, b, depths, grade):
    """Compute even-subgraph coefficients for a x b x depth using even ports.

    grade specifies half the maximal horizontal, vertical and depth degrees.
    A free endpoint gives even counts in each axis in the returned polynomial.
    """
    dx, dy, dz = grade
    n=a*b
    dim=1 << (n-1)
    ids=np.arange(dim,dtype=np.int32)
    arr=np.zeros((dim,dz+1,2*dy+1,2*dx+1),dtype=np.uint64)
    arr[0,0,0,0]=1
    population=np.fromiter((s.bit_count()//2+s.bit_count()%2 for s in range(dim)),
                           count=dim,dtype=np.int32)
    edges = [(i,i+1,0) for i in range(n) if i%b+1 < b]
    edges += [(i,i+b,1) for i in range(n-b)]
    output={}
    for depth in range(1,max(depths)+1):
        for i,j,axis in edges:
            assert int(arr.max())<2**63
            index=ids^(((1<<i)^(1<<j))&(dim-1))
            if axis==0:
                arr[:,:,:,1:] += arr[index,:,:,:-1]
            else:
                arr[:,:,1:,:] += arr[index,:,:-1,:]
        if depth in depths:
            output[depth] = {(i,j,k):int(arr[0,k,2*j,2*i])
                             for i,j,k in product(range(dx+1),range(dy+1),range(dz+1))}
        if depth < max(depths):
            for d in range(dz+1):
                select=population==d
                if d:
                    arr[select,d:]=arr[select,:-d]
                    arr[select,:d]=0
            arr[population>dz]=0
    return output


def log_unit(unit):
    """Formal logarithm from Euler's differential identity D(exp f)=exp(f) Df."""
    euler={}
    for s in sorted(unit,key=sum):
        if not any(s):
            euler[s]=0
            continue
        acc=sum(s)*unit[s]
        for t,v in euler.items():
            if all(a<=b for a,b in zip(t,s)):
                acc-=v*unit[tuple(b-a for a,b in zip(t,s))]
        euler[s]=acc
    return {s:Fraction(v,sum(s)) if any(s) else Fraction(0) for s,v in euler.items()}


def bulk():
    boxes={}
    for a,b in [(3,3),(3,4),(4,4)]:
        for c,u in directional_boxes(a,b,[3,4,5],(3,3,4)).items():
            boxes[a,b,c]=log_unit(u)
    for dz in [3,4]:
        grade=(3,3,dz)
        result=0
        for a,b,c in product((3,4),(3,4),(dz,dz+1)):
            sign=(-1)**((a==3)+(b==3)+(c==dz))
            # Exponents along a and b coincide, so transposing that section is safe.
            result+=sign*boxes[min(a,b),max(a,b),c][grade]
        print("directional bulk",grade,result,flush=True)


if __name__ == "__main__":
    bulk()
