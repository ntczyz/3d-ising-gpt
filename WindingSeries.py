"""Exact winding pressure coefficients for a tilted cubic torus, t=tanh K.

Run without arguments for 2x2 and 4x2 at height 8, through order 6.
The frontier polynomial recurrence applies at arbitrary order and has
exponential frontier cost. All arithmetic stays integral or rational.
"""
from collections import defaultdict
from fractions import Fraction
from math import comb
import argparse

def even_counts(lx, ly, height, degree, *, twist_x=False, twist_y=False):
    def vertex(h,x,y):
        return (h%height*lx+x%lx)*ly+y%ly
    edges=[(vertex(h,x,y),vertex(h+1,x+dx,y+dy),
            -1 if (twist_x and x+dx == lx) ^ (twist_y and y+dy == ly) else 1)
           for h in range(height) for x in range(lx) for y in range(ly)
           for dx,dy in [(1,0),(0,1),(0,0)]]
    last={v:k for k,(a,b,_) in enumerate(edges) for v in (a,b)}
    # At selected degree j, key P records vertices of odd degree so far.
    states=[{0:1}]+[{} for j in range(degree)]
    for k,(a,b,sign) in enumerate(edges):
        mask=(1<<a)^(1<<b)
        closing=sum(1<<v for v in (a,b) if last[v]==k)
        nxt=[defaultdict(int) for j in range(degree+1)]
        for j,group in enumerate(states):
            for odd,count in group.items():
                if not (odd & closing):
                    nxt[j][odd]+=count
                changed=odd^mask
                if j<degree and not (changed & closing) and changed.bit_count()<=2*(degree-j-1):
                    nxt[j+1][changed]+=sign*count
        states=nxt
    return [group.get(0,0) for group in states]

def pressure_coefficients(lx,ly,height,degree,*,twist_x=False,twist_y=False):
    a=even_counts(lx,ly,height,degree,twist_x=twist_x,twist_y=twist_y)
    # For log A = sum b_j t^j, take A'=A*(log A)'.
    b=[Fraction(0)]
    for j in range(1,degree+1):
        b.append(a[j]-sum(i*b[i]*a[j-i] for i in range(1,j))/Fraction(j))
    return [v/(lx*ly*height) for v in b]

def rooted_paths(length, side):
    # Independent check by directly lifting simple cycles. The target
    # has positive x wrapping and zero y winding; the diagonal family
    # has an equal count by permuting the physical y and z axes.
    start=(0,0,0)
    target=(side,0,-side)
    moves=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
    key=lambda v:(v[0]%side,v[1]%side,sum(v))
    visited={key(start)}
    def visit(pos,left):
        if left==0: return int(pos==target)
        total=0
        for step in moves:
            q=tuple(a+b for a,b in zip(pos,step))
            if sum(abs(a-b) for a,b in zip(q,target))>left-1: continue
            w=key(q)
            if w in visited and not (left==1 and q==target): continue
            if left==1: total+=int(q==target)
            else:
                visited.add(w)
                total+=visit(q,left-1)
                visited.remove(w)
        return total
    return visit(start,length)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--side',type=int,default=2)
    p.add_argument('--height',type=int,default=8)
    p.add_argument('--order',type=int,default=6)
    args=p.parse_args()
    s,h,r=args.side,args.height,args.order
    if s<2 or h<3 or r<0: p.error('Require side >= 2, height >= 3 and order >= 0.')
    base=pressure_coefficients(s,s,h,r)
    cover=pressure_coefficients(2*s,s,h,r)
    print('x-doubling pressure coefficients:',[str(x-y) for x,y in zip(base,cover)])
    for n in (2,3,4):
        c=comb(2*n,n)
        for j,expected in ((2*n,c),(2*n+2,4*c*(n*n+n-1))):
            actual=rooted_paths(j,n)
            assert actual==expected
            print('L, order, rooted single-family count:',n,j,actual)
