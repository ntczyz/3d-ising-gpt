"""Independent exact orbit sums for the translation- and square-invariant pair trial."""
from itertools import combinations

from fractions import Fraction

L=4
N=L*L
def pt(i,j):
    return (i%L)*L+(j%L)
def edge(i,j):
    return (1<<i)|(1<<j)
bonds=[edge(pt(i,j),k) for i in range(L) for j in range(L) for k in (pt(i+1,j),pt(i,j+1))]
h=[0]*(1<<N)
h[0]=1
for e in bonds:
    h=[3*v+h[i^e] for i,v in enumerate(h)]
def separation(a,b):
    ra,ca=divmod(a,L);rb,cb=divmod(b,L)
    nearest=lambda x:min(x%L,(-x)%L)
    return tuple(sorted((nearest(ra-rb),nearest(ca-cb))))
classes={s:[] for s in [(0,1),(0,2),(1,1),(1,2),(2,2)]}
for a,b in combinations(range(N),2):classes[separation(a,b)].append(edge(a,b))
orbits=[[0]]+list(classes.values())
# S (normalized high-temperature symmetric matrix) has entries
# t^{(|s|+|r|)/2} h[s xor r]/3^32. Common denominator is 3^34.
den=3**34
M=[[sum(h[g[0]^r] for r in k)*3**(2-int(i!=0)-int(j!=0)) for j,k in enumerate(orbits)] for i,g in enumerate(orbits)]
# Positive rational witness. All conclusions below use integer arithmetic.
w=[1000000000000,241712136721,228111579670,228111579670,224112803440,222482855558]
ratio=[Fraction(sum(vv*ww for vv,ww in zip(row,w)),den*wi) for row,wi in zip(M,w)]
assert min(ratio)*10**8 > 887655954 and max(ratio)*10**8 < 887655955
print('orbit sizes',list(map(len,orbits)),'vacuum',float(Fraction(M[0][0],den)))
print('compressed Perron root lies strictly between 8.87655954 and 8.87655955')
