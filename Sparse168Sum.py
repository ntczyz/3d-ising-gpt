"""Exact sum over the whole bipartite forest family by degree weights."""
from functools import cache
from math import comb
from fractions import Fraction as Q
from pathlib import Path
import json
from Sparse168 import C,S,column_info,masks,forest_value


def forest_sum(m,n,p,c,s):
    def branch(sign):
        def char(l):
            a=(1+c)**(m-l)*(1-c)**l
            b=(1-c)**(m-l)*(1+c)**l
            return (a+b)/2-1+(sign*(-1)**l*s**m if m%2==0 else 0)
        chis=[char(l) for l in range(m+1)]
        weights=[sum(comb(m,l)*x**d for l,x in enumerate(chis))/2**m for d in range(n+1)]
        assert weights[:2]==[1,0]

        @cache
        def degree(b,k):
            # Assign k labeled entries of the Pruefer sequence to b right vertices.
            if b==0:
                return Q(int(k==0))
            return sum(comb(k,r)*weights[r+1]*degree(b-1,k-r) for r in range(1,k+1))

        @cache
        def tree(a,b):
            return Q(int(a==1)) if b==0 else a**(b-1)*degree(b,a-1)

        @cache
        def forest(u,v):
            if u==0:
                return Q(1)
            # Component of the first labeled left vertex.
            return sum(comb(u-1,a-1)*comb(v,b)*tree(a,b)*forest(u-a,v-b)
                       for a in range(1,u+1) for b in range(min(v,a-1)+1))
        return forest(n,p)
    return (branch(1)+branch(-1))/2


def one(shape,brute):
    m,n,p=shape
    total=forest_sum(m,n,p,C,S)
    count=forest_sum(m,n,p,Q(1),Q(0))
    assert count.denominator==1
    D=2*(m*n+m*p+n*p-m-n-p)+4
    if brute:
        t=q=0
        for active in masks(shape):
            f,l=column_info(shape,active)
            if f:
                t+=forest_value(m,len(active),l)
                q+=1
        assert t==total and q==count
    return dict(half=shape,dimension=D,brute=brute,all_sector_count=2**((m-1)*(n-1)*p),
                forest_sector_count=int(count),physical_contribution=str(total*2**D))


if __name__=='__main__':
    rows=[one(shape,True) for shape in ((2,2,2),(2,3,3),(3,3,2),(3,4,2),(4,3,2),
                                        (4,2,4),(5,2,3),(2,5,3))]
    rows.extend(one(shape,False) for shape in ((5,8,4),(8,8,8),(10,10,10)))
    for r in rows:
        print(r['half'],r['forest_sector_count'])
    Path(__file__).with_suffix('.json').write_text(
        json.dumps(dict(K='log(2)/4',tests=rows),indent=2)+'\n')
