"""Exact axial resummation for the infinite lattice, using rectangular finite differences.

The transverse jet has total order at most eight. Even Walsh sectors have axial multiplier
s**(number_of_spins/2), s=tanh(Kx)**2. Polynomial numerators are integral.
"""
from collections import Counter
from functools import cache
from Root97 import fmpz_mat  # locate the project's FLINT distribution
from flint import fmpz_poly as Poly
from fractions import Fraction

one = Poly([1])
s = Poly([0,1])
# lcm of (1-s**k) for k=1,...,4, normalized at the origin.
U = (1-s)*(1+s)*(1+s+s**2)*(1+s**2)
powers = [U**j for j in range(9)]

def boundary_masks(width, height, max_a, max_b):
    bonds = [(1 << (i*height+j) | 1 << ((i+1)*height+j),1,0)
             for i in range(width-1) for j in range(height)]
    bonds += [(1 << (i*height+j) | 1 << (i*height+j+1),0,1)
              for i in range(width) for j in range(height-1)]
    subsets = Counter({(0,0,0):1})
    for mask,a,b in bonds:
        subsets.update({(i+a,j+b,k^mask):v for (i,j,k),v in subsets.items()
                        if i+a<=max_a and j+b<=max_b})
    return {(i,j):[(mask,v) for (a,b,mask),v in subsets.items() if (a,b)==(i,j)]
            for i in range(max_a+1) for j in range(max_b+1)}

@cache
def volume(width,height,max_a=4,max_b=4):
    moves = boundary_masks(width,height,max_a,max_b)
    forcing = {(i,j):{} for i in range(max_a+1) for j in range(max_b+1)}
    root = {}
    vector = {}
    for m in range(9):
        for i in range(max(0,m-max_b),min(max_a,m)+1):
            j = m-i
            f = forcing[i,j]
            if m == 0:
                r = {0:one}
            else:
                l = f.get(0,Poly([]))
                if l: root[i,j] = l
                f.pop(0,None)
                f = {k:v.left_shift(k.bit_count()//2) for k,v in f.items() if v}
                for (a,b),c in root.items():
                    if a<=i and b<=j and a+b<m:
                        for k,v in vector[i-a,j-b].items():
                            f[k] = f.get(k,0)-c*v
                r = {k:v*(U//(one-s**(k.bit_count()//2))) for k,v in f.items() if v}
            vector[i,j] = r
            for (a,b),steps in moves.items():
                if not steps or not a+b or i+a>max_a or j+b>max_b: continue
                dest = forcing[i+a,j+b]
                for k,v in r.items():
                    v = v*powers[a+b-1]
                    for mask,count in steps:
                        t = k^mask
                        dest[t] = dest.get(t,0) + (v if count==1 else count*v)
    # y d(log lambda)/dy = (y d(lambda)/dy)/lambda.
    deriv = {}
    for m in range(1,9):
        for i in range(max(0,m-max_b),min(max_a,m)+1):
            j = m-i
            v = i*root.get((i,j),Poly([]))*U
            for (a,b),l in root.items():
                if a<=i and b<=j and a+b<m:
                    v -= U*l*deriv.get((i-a,j-b),Poly([]))
            deriv[i,j] = v
    return deriv

def bulk(a,b):
    w,h = a//2+1,b//2+1
    top = (volume(w,h,a,b)[a,b]-volume(w-1,h,a,b)[a,b]
           -volume(w,h-1,a,b)[a,b]+volume(w-1,h-1,a,b)[a,b])
    den = a*powers[a+b]
    common = top.gcd(den)
    top,den = top//common,den//common
    if den[0]<0: top,den=-top,-den
    return top,den

if __name__ == '__main__':
    for a,b in [(2,2),(4,2),(6,2),(4,4)]:
        n,d = bulk(a,b)
        # nearest axial correlation = 2*x*(1-s) d/ds of the reduced pressure
        c,e=2*(one-s)*(n.derivative()*d-n*d.derivative()),d*d
        g=c.gcd(e)
        c,e=c//g,e//g
        if e[0]<0:c,e=-c,-e
        print((a,b),'pressure',n, d.factor(),'correlation/x',c,e.factor(),flush=True)
        series=[]
        for k in range(7):
            series.append((Fraction(int(c[k]))-sum(int(e[j])*series[k-j] for j in range(1,k+1)))/int(e[0]))
        print('axial powers 1,3,...,13:',series,flush=True)
