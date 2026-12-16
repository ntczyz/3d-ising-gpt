"""Minimal crossings of consecutive transverse shells.
Each height entry is a pair ([s^0],[s^2]) after removal of s^m.
The two kernels come from independent 1D Ising columns.
"""
from collections import Counter
from itertools import combinations,product
from Project189 import radius,disk,CORE
from Mode189 import kernel
def neighbors(p):
    x,y=p
    return [(x+dx,y+dy) for dx,dy in ((1,0),(0,1),(-1,0),(0,-1))]
def advance(F,same):
    # K(m-j)+K(m+j) for two different sites, K(m-j)-K(m+j) at one site.
    # For the different-site case the j=0 contribution is counted only once.
    a=0
    h=0
    b=0
    g=0
    row=[]
    sign=-1 if same else 1
    for m,(u,v) in enumerate(F[:-1]):
        if m or not same:
            a+=u
            h+=a
            b+=v
            g+=b
        row.append((h,g+2*a+2*F[m+1][0]+sign*(m+2)*F[1][0]))
    return tuple(row)

def add(F,G):
    assert len(F)==len(G)
    return tuple((p+u,q+v) for (p,q),(u,v) in zip(F,G))

def layers(R,cap,points=None):
    assert R>=2
    if points is None:points=disk(R)
    rings=[sorted(v for v in points if radius(v)==i) for i in range(R+1)]
    ht=cap+R-2
    # Kernel on a single vertical chain.
    row={(z,z):((1,0),)*(ht+1) for z in rings[R]}
    zero=((0,0),)*(ht+1)
    for r in range(R-1,1,-1):
        kids={p:set(rings[r+1]).intersection(neighbors(p)) for p in rings[r]}
        prev={}
        for p,q in product(rings[r],repeat=2):
            S=zero
            for u,v in product(kids[p],kids[q]):
                if (u,v) in row:S=add(S,row[u,v])
            if S!=zero:prev[p,q]=advance(S,p==q)
        row=prev
        zero=zero[:-1]
    # One response for each leaf pair, with two contact edges. Equal leaves
    # use ordered neighbours because the lower and higher contact are distinct.
    diag=pair=zero
    for p,q in combinations(CORE[2:],2):
        for u,v in product(set(neighbors(p))&set(rings[2]),set(neighbors(q))&set(rings[2])):
            if (u,v) in row:
                assert (p[0]<=0)==(q[0]<=0)
                pair=add(pair,row[u,v])
    for p in CORE[2:]:
        for u,v in product(set(neighbors(p))&set(rings[2]),repeat=2):
            if (u,v) in row:diag=add(diag,row[u,v])
    return dict(diag=diag,pair=pair)

def mixed(kernels,n):
    r=[0,0,0]
    for kind,seq in kernels.items():
        for j,v in kernel(n,kind,0).items():
            r[0]+=v*seq[j][0]
            r[1]+=v*seq[j][1]
        for j,v in kernel(n,kind,2).items():r[2]+=v*seq[j][0]
    return tuple(r)
