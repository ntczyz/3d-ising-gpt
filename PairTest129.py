"""Find all-temperature obstructions for individual blocks, including test for positive-axis crossings."""
from Metric129 import AA as A
from Structure129 import block,det3,P
from itertools import combinations_with_replacement
sets=[]
one=P([1])
zero=P([])
d=one
for c,r in [(1,1),(1,-1),(-1,1),(-1,-1)]:
    B=block(A,c,r); m=len(B)
    tr=sum(B[i][i] for i in range(m))
    if m==1:
        co=[one,-tr];d*=tr
    else:
        h=sum(B[k][k]*B[l][l]-B[k][l]*B[l][k] for k in range(3) for l in range(k))
        b=det3(B); co=[one,-tr,h,-b]; d*=b
    sums=[P([m])]
    for i in range(1,73):
        sums.append(-sum((co[j]*sums[i-j] for j in range(1,min(i,m+1))),zero)
                    -(i*co[i] if i<=m else 0))
    sets.append(sums)
for i,j in combinations_with_replacement(range(4),2):
    n=int(sets[i][0][0]*sets[j][0][0])
    vals=[sets[i][4*k]*sets[j][4*k] for k in range(n+1)]
    poly=[one]
    for k in range(1,n+1):
        poly.append(-sum((poly[l]*vals[k-l] for l in range(k)),zero)//k)
    test=zero
    for coeff in poly: test=test*d+coeff
    coef=list(test(P([1,1])))
    signs=[(s>0)-(s<0) for s in coef if s]
    print("clusters",i,j,"deg",test.degree(),"sign changes", sum(s!=t for s,t in zip(signs,signs[1:])), "first", signs[0],flush=True)
    if i==0:
        import scipy.optimize as so
        import numpy as np
        from mpmath import mp
        mp.dps=50
        coeval=lambda a: mp.polyval([int(x) for x in reversed(test.coeffs())],mp.mpf(a))
        if signs[0]!=signs[-1]:
            from flint import fmpz_poly as IP
            def signs_at(a):
                from fractions import Fraction
                rat=Fraction(a)
                n,m=rat.numerator,rat.denominator
                # scale by denominator to keep the exact sign
                val=0;den=1
                for u in reversed(test.coeffs()):
                    val=n*val+int(u)*den
                    den*=m
                return (val>0)-(val<0)
            top=2
            while signs_at(top)==signs[0]:top*=2
            low=1.
            for _ in range(35):
                mid=(low+top)/2.
                if signs_at(mid)==signs[0]:low=mid
                else:top=mid
            a=mp.mpf((top+low)/2)
            ev=sorted(mp.eigsy(mp.matrix([[mp.polyval([int(co) for co in reversed(p.coeffs())],a) for p in row] for row in A]),eigvals_only=True))
            g=mp.fprod(ev)**mp.mpf(".25")
            print("cross",i,j,float(a),min((float(abs(ev[u]*ev[v]/g-1)),u,v) for u,v in combinations_with_replacement(range(8),2)))
s0=sets[0]
for kind in ["diag","off"]:
 vals=[s0[8*k] if kind=="diag" else (s0[4*k]**2-s0[8*k])//2 for k in range(4)]
 p=[one]
 for k in range(1,4):p.append(-sum((p[l]*vals[k-l] for l in range(k)),zero)//k)
 R=zero
 for c in p:R=R*d+c
 cc=[(s>0)-(s<0) for s in R(P([1,1])) if s]
 print(kind, sum(s!=t for s,t in zip(cc,cc[1:])),cc[0],cc[-1])
for lb,ub in [(1.67285,1.67286),(3.26951,3.26953)]:
 for a in [lb,ub]:
    ev=sorted(mp.eigsy(mp.matrix([[mp.polyval([int(co) for co in reversed(p.coeffs())],mp.mpf(a)) for p in row]for row in A]),eigvals_only=True))
    print("bounds",a,[float(x) for x in [ev[0],ev[-1],mp.fprod(ev)**mp.mpf(".25"), ev[0]*ev[-1]/(mp.fprod(ev)**mp.mpf(".25"))]])

