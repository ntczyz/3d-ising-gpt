"""Kac–Ward strip/cylinder symbols versus actual finite Ising transfers."""
from fractions import Fraction as F
from pathlib import Path
import json
import numpy as np
import sympy as s


def horizontal_determinant(m,a,b,cycle):
    n=m if cycle else m+1
    edges=[(i,(i+1)%n) for i in range(m)]
    arcs=[(e,u,v,sign) for e,(i,j) in enumerate(edges)
          for u,v,sign in ((i,j,1),(j,i,-1))]
    matrix=s.eye(2*m)
    for i,(e,u,v,h) in enumerate(arcs):
        for j,(f,w,x,k) in enumerate(arcs):
            if v==w:
                val=a if h==k else -h*b
                matrix[i,j]-=(-1 if cycle and f==m-1 else 1)*val
    return matrix.det()


def validate_determinants():
    count=0
    for a,b in ((F(1,7),F(3,11)),(F(3,5),F(-2,3)),(F(1,3),F(0))):
        trace=1+a*a+b*b
        path=[1,1+b*b]
        circle=[2,trace]
        for m in range(2,8):
            path.append(trace*path[-1]-a*a*path[-2])
            circle.append(trace*circle[-1]-a*a*circle[-2])
        for m in range(1,8):
            assert horizontal_determinant(m,a,b,False)==path[m]
            count+=1
            if m>=3:
                assert horizontal_determinant(m,a,b,True)==circle[m]+2*a**m
                count+=1
    return count


def actual_pressure(n,t,v,cycle=False):
    """True parity-projected even-subgraph transfer; no planar formula."""
    if n<=1:
        return 0.0
    edges=[(1<<i) | (1<<(i+1)) for i in range(n-1)]
    if cycle:
        edges.append((1<<(n-1)) | 1)
    layers=np.zeros(1<<n)
    layers[0]=1
    masks=np.arange(1<<n)
    for edge in edges:
        layers=layers+t*layers[masks^edge]
    even=np.array([i for i in masks if int(i).bit_count()%2==0])
    w=np.array([v**(int(i).bit_count()/2) for i in even])
    transfer=w[:,None]*layers[even[:,None]^even[None,:]]*w[None,:]
    return float(np.log(np.linalg.eigvalsh(transfer)[-1]))


def nodes(t,v,size=512):
    theta=(2*np.pi/size)*np.arange(size)
    den=1+v*v-2*v*np.cos(theta)
    a=t*(1-v*v)/den
    b=2*t*v*np.sin(theta)/den
    trace=1+a*a+b*b
    lam=(trace+np.sqrt((trace-2*a)*(trace+2*a)))/2
    q=a/lam
    d=(a*b/(1+b*b-a*q))**2
    return b,lam,q,q*q,d


def path_weight(m,node):
    b,lam,q,r,d=node
    if m==1:
        return np.log1p(b*b).mean()/2
    return np.log1p(d*r**(m-2)*(1-r)**2/(1+d*r**(m-1))**2).mean()/2


def cycle_weight(m,node):
    b,lam,q,r,d=node
    correction=d*r**(m-2)*(1-r)/(1+d*r**(m-1))
    return (np.log1p(q**m)+(m/2)*np.log1p(correction)).mean()


def validate_transfers(t,v):
    b,lam,q,r,d=node=nodes(t,v)
    discrepancies=[]
    for n in range(2,9):
        value=((n-1)*np.log(lam)-np.log1p(d)+np.log1p(d*r**(n-1))).mean()/2
        discrepancies.append(abs(value-actual_pressure(n,t,v)))
        if n>=4:
            circle=(n*np.log(lam)/2+np.log1p(q**n)).mean()
            discrepancies.append(abs(circle-actual_pressure(n,t,v,True)))
    return float(max(discrepancies))


def sums(t,v):
    b,lam,q,r,d=node=nodes(t,v)
    one_bend=2*np.log1p(d).mean()
    directed=np.log1p(b*b).copy()
    rectangles=np.zeros_like(b)
    for k in range(1,25):
        y=r**k
        z=q**k
        sign=(-1)**(k+1)/k
        tail=2*(3-3*y-2*y*y)/((1-2*y-y*y)*(1-2*y))
        directed+=.5*sign*d**k*(1-y)**2*tail
        rectangles+=sign*(z**4/(1-z*z)**2+2*d**k*(1-y)*y*y/(1-y*y)**3)
    # Independent direct summation by length, with integer orientation counts.
    dc=[1,3]
    for m in range(2,65):
        dc.append(2*dc[-1]+dc[-2])
    dir_series=sum(2*(dc[m]-2**m)*path_weight(m,node) for m in range(1,65))
    rect_series=sum((m//2-1)*cycle_weight(m,node) for m in range(4,65,2))
    bend_series=sum(4*(m-1)*path_weight(m,node) for m in range(2,65))
    assert max(abs(dir_series-directed.mean()),abs(rect_series-rectangles.mean()),
               abs(bend_series-one_bend))<1e-13
    return dict(t=t,v=v,partially_directed_paths=float(directed.mean()),
                one_bend_paths_included=float(one_bend),rectangular_polygons=float(rectangles.mean()))


if __name__=="__main__":
    cases=[(0.2,0.2),(0.218,0.218),(0.13,0.36),(0.18,0.0)]
    errors=[validate_transfers(t,v) for t,v in cases]
    assert max(errors)<1e-12
    data=dict(exact_determinants=validate_determinants(),
              max_transfer_discrepancy=max(errors),examples=[sums(t,v) for t,v in cases])
    Path(__file__).with_suffix(".json").write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps(data))
