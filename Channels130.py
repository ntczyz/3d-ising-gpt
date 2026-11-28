"""One refinement of the actual cubic edge plus its four incident plaquettes."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
def paths(lens,w):
    edges=[(0,1)]
    inn=[]
    n=2
    for length in lens:
        middle=list(range(n,n+length-1));n+=length-1
        route=[0,*middle,1]
        edges+=list(zip(route,route[1:]))
        inn.append(middle)
    weights=[w**sum(((s>>i)^(s>>j))&1 for i,j in edges) for s in range(1<<n)]
    z=sum(weights)
    def segment(l,x,sign):
        return ((1+x)**l+sign*(1-x)**l)/2
    cond=[(1 if e==1 else w)*prod(segment(l,w,e) for l in lens) for e in (1,-1)]
    prob=[x/sum(cond) for x in cond]
    for count in range(len(lens)+1):
        for group in combinations(range(len(lens)),count):
            marked=[1]+[i for k in group for i in inn[k]]
            hist=Counter()
            for s,W in enumerate(weights):
                tag=sum((((s>>i)^s)&1)<<j for j,i in enumerate(marked))
                hist[tag]+=W
            actual=sum(v*v for v in hist.values())/z**2
            predicted=sum(prob[j]**2*prod(segment(lens[k],w*w,e)/segment(lens[k],w,e)**2
                                          for k in group) for j,e in enumerate((1,-1)))
            assert actual==predicted
    print(lens,'C',prob[0]-prob[1],'all joint survival moments verified')
if __name__=='__main__':
    paths([3,3,3,3],Fraction(1,2));paths([2,3,4],Fraction(2,3))
