"""Planar even-subgraph evaluation of the visible tiled mirror trial for a 3x4 section."""
from fractions import Fraction as F
from math import atan2,pi
from itertools import product
import numpy as np

def geometry(h,w):
    edges=[];match=[]
    for i in range(h):
        for j in range(w):
            v=i*w+j
            if j+1<w:
                if j%2==0:match.append(len(edges))
                edges.append((v,v+1))
            if i+1<h:edges.append((v,v+w))
    es={e:k for k,e in enumerate(edges)}
    faces=[]
    for i in range(h-1):
        for j in range(w-1):
            a=i*w+j
            faces.append(sum(1<<es[k] for k in [(a,a+1),(a,a+w),(a+1,a+w+1),(a+w,a+w+1)]))
    return edges,match,faces

def poly(h,w):
    es,m,faces=geometry(h,w);mark=sum(1<<i for i in m)
    masks=[0]
    for f in faces:masks += [s^f for s in masks]
    from collections import Counter
    return Counter(((s&mark).bit_count(),(s&~mark).bit_count()) for s in masks)

def value(h,w,q,a):
    es,m,_=geometry(h,w);t=(1-q)/(1+q);b=1+2*t*a+a*a
    ta=(t+2*a+t*a*a)/b
    return ((1+q)**(h*w)*((1+q)/2)**len(es)*(b/(1+(a/t)**2))**len(m)
            *sum(n*ta**j*t**k for (j,k),n in poly(h,w).items()))

def kw(h,w,q,a):
    es,m,_=geometry(h,w); t=(1-q)/(1+q); b=1+2*t*a+a*a;ta=(t+2*a+t*a*a)/b
    es=es+[(v,u) for u,v in es]; n=len(es)//2
    def angle(u,v): return atan2(v//w-u//w,v%w-u%w)
    mat=np.eye(2*n,dtype=np.complex128)
    for i,(u,v) in enumerate(es):
        for j,(c,d) in enumerate(es):
            if c==v and u!=d:
                turn=(angle(c,d)-angle(u,v)+pi)%(2*pi)-pi
                mat[i,j]-=(ta if i%n in m else t)*np.exp(0.5j*turn)
    return (1+q)**(h*w)*((1+q)/2)**n*(b/(1+(a/t)**2))**len(m)*np.sqrt(np.linalg.det(mat)).real

if __name__=='__main__':
    from scipy.optimize import minimize_scalar
    h,w=3,4; q=F(1,2)
    opt=minimize_scalar(lambda a:-value(h,w,.5,a),bounds=(0,.5),method='bounded')
    a=F(opt.x).limit_denominator(1000)
    R=value(h,w,q,a)
    assert abs(kw(h,w,float(q),float(a))-float(R))<1e-12
    print(a,R,float(R))
    print('rational 1/16',value(h,w,q,F(1,16)),float(value(h,w,q,F(1,16))))
