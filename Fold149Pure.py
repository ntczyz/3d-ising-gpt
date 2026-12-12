"""Integer tests of the pure-state ambiguity identities at exp K=5/4."""
from pathlib import Path
import math
import json
from Fold149Orbit import star,grid,quotient,fwht


def check(data,k=4):
    n,edges,black,group=data
    D=1<<n
    mask=D-1
    T,ind,_=quotient(n,edges,group)
    x=[1]*len(T)
    for _ in range(k):
        x=[sum(a*b for a,b in zip(row,x)) for row in T]
        g=math.gcd(*x)
        x=[a//g for a in x]
    v=[x[z] for z in ind]
    C=[fwht([v[j]*v[j^G] for j in range(D)]) for G in range(D)]
    assert min(min(row) for row in C)>=0
    W=[math.isqrt(y) for y in fwht([row[0] for row in C])]
    assert W==fwht(v)
    strict=0
    equality=0
    for A in range(D):
        reconstructed=fwht([W[B]*W[A^B] for B in range(D)])
        for G in range(D):
            assert reconstructed[G]==D*C[G][A]
            assert W[A]*W[0]>=W[G]*W[A^G]
            diff=C[0][A]*C[G][0]-C[0][0]*C[G][A]
            assert diff>=0
            if A and not A.bit_count()%2 and 0<G<mask:
                if diff>0:strict+=1
                else:equality+=1
    # Independent direct convolution, using one spin pair and a commuting mixed flip.
    A=1|2
    G=3
    Hpicked=[h for h in range(D) if (A&h).bit_count()%2]
    diff=C[0][A]*C[G][0]-C[0][0]*C[G][A]
    rhs=sum(C[h][b]*C[h^G][b^A] for h in Hpicked for b in range(D))
    assert D*diff==2*rhs
    # A vanishing residual of order two is not implied by positivity in each slice.
    bad=None
    for g in range(1,mask):
        a=g
        b=mask^g
        if C[g][a]*C[g][b]>C[g][0]*C[g][a^b]:
            bad={'A':a,'B':b,'G':g,
                 'excess_over_total_squared':(C[g][a]*C[g][b]-C[g][0]*C[g][a^b])/(C[0][0]**2)}
            break
    return {'n':n,'updates':k,'entries_checked':D*D,'strict_mixed':strict,
            'equalities_in_nontrivial_even_mixed':equality,'test_A':A,'test_G':G,
            'test_defect_over_total_squared':diff/(C[0][0]**2),
            'nonnegative_convolution_terms':sum(C[h][b]*C[h^G][b^A]>0
                for h in Hpicked for b in range(D)),
            'same_flip_positive_correlation_counterexample':bad}


if __name__=='__main__':
    out={name:check(data) for name,data in [('star',star()),('2x3',grid(2,3)),('2x4',grid(2,4))]}
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(out)
