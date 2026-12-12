"""Exact polynomials for the growing cone, in t=tanh(K).
Single half of B_r, with i >= 1, |y| <= r-i.  No fitted coefficients.
"""
from fractions import Fraction
from pathlib import Path
from collections import defaultdict
from math import comb
import json


def cone(size):
    latest={(i,y) for i in range(1,size+1) for y in range(i-size,size-i+1)}
    first={(i,y):size-i-abs(y) for i,y in latest}
    points={(i,y,d) for i,y in latest for d in range(first[i,y]+1)}
    edges=[]
    for i,y,d in points:
        for a,b,c in ((1,0,0),(0,1,0),(0,0,1)):
            other=(i+a,y+b,d+c)
            if other in points:
                edges.append(((i,y,d),other,1))
    return first,points,edges


def doubled(size, upper, lower):
    first,points,edges=cone(size)
    out=set()
    bonds=[]
    for s in (1,-1):
        def coord(p):
            i,y,d=p
            return (i,y,s*(d+int(not upper)))
        out.update(map(coord,points))
        bonds += [(coord(a),coord(b),c) for a,b,c in edges]
    if lower:
        # The newborn overlap is kept as a self-loop in the joint graph,
        # and omitted from the separate lower-face comparison.
        for (i,y),d in first.items():
            if d or upper:
                h=d+int(not upper)
                bonds.append(((i,y,h),(i,y,-h),2))
    return out,bonds


def decode(poly, bits):
    a=[]
    for _ in range((poly.bit_length()+bits-1)//bits):
        a.append(poly % (1<<bits))
        poly >>= bits
    return a


def multiply(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            out[i+j]+=u*v
    return out


def even_poly(points,edges):
    # Coefficient bound: every edge subset contributes to just one power.
    # Base 2^bits stores all integer polynomial coefficients without carry.
    bits=len(edges)+1
    order=sorted(points,key=lambda p:(p[1],p[0],p[2]))
    pos={p:i for i,p in enumerate(order)}
    bucket=defaultdict(list)
    for p,q,c in edges:
        i,j=sorted((pos[p],pos[q]))
        bucket[i].append(((1<<i)^(1<<j),c*bits))
    dp={0:1}
    for i in range(len(order)):
        for flip,shift in sorted(bucket[i]):
            nxt=dp.copy()
            for s,v in dp.items():
                z=s^flip
                nxt[z]=nxt.get(z,0)+(v<<shift)
            dp=nxt
        dp={s:v for s,v in dp.items() if not (s>>i)&1}
    assert len(dp)==1
    return decode(dp[0],bits)


def one_copy(size):
    # Independent single-copy boundary recurrence by source masks.
    first,P,E=cone(size)
    pos={p:1<<i for i,p in enumerate(sorted(P))}
    bits=2*len(E)+size**2+1
    masks={0:1}
    for p,q,_ in E:
        flip=pos[p]^pos[q]
        nxt=masks.copy()
        for s,v in masks.items():
            nxt[s^flip]=nxt.get(s^flip,0)+(v<<bits)
        masks=nxt
    top=sum(m for (i,y,d),m in pos.items() if not d)
    low=sum(pos[i,y,d] for (i,y),d in first.items() if d)
    bound=top|low
    coeff=sum((v*v)<<(bits*2*(s&low).bit_count()) for s,v in masks.items() if not (s & ~bound))
    coeff*=(1+(1<<(2*bits)))**(2*size-1)
    return decode(coeff,bits)


def matrix_test(size,p,q,poly,bulk):
    # Completely separate direct VD product for one rational t=p/q.
    # Legs not yet born propagate by identities. V=(q+p ss')/(2q).
    import numpy as np
    first,P,E=cone(size)
    axes=sorted(first,key=lambda v:-first[v])
    order={v:i for i,v in enumerate(axes)}
    L=2**len(axes)
    X=np.eye(L,dtype=object)
    idx=np.arange(L)
    denom=1
    for r in range(size):
        active=[i for i,v in enumerate(axes) if first[v]>=size-1-r]
        for i in active:
            X=(q+p)*X+(q-p)*X[:,idx^(1<<i)]
            denom*=2*q
        for v,i in order.items():
            for u in ((v[0]+1,v[1]),(v[0],v[1]+1)):
                if u not in order or i not in active or order[u] not in active:
                    continue
                j=order[u]
                X*=np.asarray([q+p if ((z>>i)^(z>>j))&1==0 else q-p for z in idx],dtype=object)
                denom*=q
    def value(coeff):
        t=Fraction(p,q)
        return sum(c*t**i for i,c in enumerate(coeff))
    gram=Fraction(int((X*X).sum()),denom**2)
    assert gram==value(poly)
    assert Fraction(int(X.sum()),denom)==L*value(bulk)
    return str(gram)


def exact_bounds(size,base,joint,top,low):
    # Correlation comparison on each face, with no floating-point decisions.
    def value(poly,t):
        return sum(c*t**j for j,c in enumerate(poly))
    def planar(vertices,triangular,t):
        dirs=[(1,0),(0,1)]+([(1,-1)] if triangular else [])
        pts={(i,y,0) for i,y in vertices}
        bonds=[((i,y,0),(i+dx,y+dy,0),1) for i,y in vertices
               for dx,dy in dirs if (i+dx,y+dy) in vertices]
        poly=even_poly(pts,bonds)
        return (1+t*t)**len(bonds)*value(poly,2*t/(1+t*t))/value(poly,t)**2
    first,_,_=cone(size)
    faces=[{p for p,d in first.items() if d and (p[1]>=0)==side} for side in (True,False)]
    for t in [Fraction(1,12),Fraction(1,4),Fraction(1,2),Fraction(3,4)]:
        c0=value(base,t)**2
        R=value(joint,t)/c0
        Rt=value(top,t)/c0
        Rl=value(low,t)/c0
        assert R>=(1+t*t)**(2*size-1)*Rt*Rl
        assert Rt>=planar(first,False,t)
        # u=tanh(J_tri) >= t^2/(1+t^2), tanh(K/6)>=t/6.
        u=t**4/(36*(1+t*t))
        assert Rl>=planar(faces[0],True,u)*planar(faces[1],True,u)
        assert Rt>=(1+t*t)**(size*size-1)
        assert Rl>=(1+t**8)**max(0,(size-1)**2-1)

def check(size):
    _,points,edges=cone(size)
    base=even_poly(points,edges)
    top=even_poly(*doubled(size,True,False))
    low=even_poly(*doubled(size,False,True))
    joint=even_poly(*doubled(size,True,True))
    exact_bounds(size,base,joint,top,low)
    if size<=3:
        assert one_copy(size)==joint
    assert joint[0]==1 and joint[2]==size*(2*size-1)
    r=2*size-1
    common=[comb(r,j//2) if j%2==0 else 0 for j in range(2*r+1)]
    left=multiply(joint,multiply(base,base))
    right=multiply(common,multiply(top,low))
    diff=[(left[i] if i<len(left) else 0)-(right[i] if i<len(right) else 0)
          for i in range(max(len(left),len(right)))]
    if size>=2:
        assert diff[:5]==[0,0,0,0,2*size-3]
    out={'sites':len(points),'edges':len(edges),'base':base,'top':top,'lower_without_newborn':low,
         'joint':joint,'cross_first_terms':diff[:11],
         'verified_single_copy':size<=3,'rational_bounds_t':['1/12','1/4','1/2','3/4']}
    if size<=3:
        out['direct_gram_t_equals_1_4']=matrix_test(size,1,4,joint,base)
    return out


if __name__=='__main__':
    out={n:check(n) for n in range(1,5)}
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    for n,row in out.items():
        print(n,row['sites'],row['edges'],row['joint'][:11],row['cross_first_terms'])
