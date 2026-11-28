"""Eliminate the five hidden spin columns of the open 3x3 section exactly."""
from itertools import product
from math import prod

# Arm bits N,E,S,W. Hidden bits center, NW, NE, SE, SW.
NEIGHBORS = ((0,1,2,3),(3,0),(0,1),(1,2),(2,3))
def mismatch(a,i,s):
    return sum(((a >> j)&1)!=s for j in NEIGHBORS[i])

def conditional_row(history,q,p):
    # Hidden boundary after an ordered history a,b, no arm longitudinal factors.
    local=[]
    for i in range(5):
        pair=[1,1]
        for n,a in enumerate(history):
            if n:
                pair=[(pair[0]+q*pair[1])%p,(q*pair[0]+pair[1])%p]
            pair=[pair[z]*pow(q,mismatch(a,i,z),p)%p for z in range(2)]
        local.append(pair)
    return [prod(l[(s>>i)&1] for i,l in enumerate(local))%p for s in range(32)]

def independent_rows(length,q=51,p=101):
    basis={}
    selected=[]
    for word in product(range(16),repeat=length):
        row=conditional_row(word,q,p)
        for j in sorted(basis):
            e=row[j]
            row=[(x-e*y)%p for x,y in zip(row,basis[j])]
        if any(row):
            j=next(k for k,v in enumerate(row) if v)
            inv=pow(row[j],-1,p)
            basis[j]=[x*inv%p for x in row]
            selected.append(word)
            if len(selected)==32: break
    return selected
if __name__=='__main__':
    from sympy import Matrix
    print("length two",len(independent_rows(2)))
    words=independent_rows(3)
    print(len(words),words)
    matrix=Matrix([conditional_row(w,51,101) for w in words])
    print('det mod 101',int(matrix.det())%101)

