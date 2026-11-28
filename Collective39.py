"""Connected Walsh coefficients of an actual 3x3 open tube through degree ten."""
from collections import Counter
from itertools import combinations
from fractions import Fraction

N, D = 9, 10
M = 1 << N
edges = [(1<<i) | (1<<j) for i in range(N) for j in (i+1, i+3)
         if j<N and (j==i+3 or i//3==j//3)]

def hadamard(rows):
    rows = [r[:] for r in rows]
    for k in range(N):
        for i in range(M):
            j = i ^ (1<<k)
            if i<j:
                a,b = rows[i],rows[j]
                rows[i]=[x+y for x,y in zip(a,b)]
                rows[j]=[x-y for x,y in zip(a,b)]
    return rows

def transfer(state):
    for e in edges:
        state = [[row[0]]+[row[k]+state[i^e][k-1] for k in range(1,D+1)]
                 for i,row in enumerate(state)]
    return [[row[k-i.bit_count()] if k>=i.bit_count() else 0 for k in range(D+1)]
            for i,row in enumerate(state)]

def log_coeff(state):
    vals=hadamard(state)
    for a in vals:
        assert a[0]==1
        d=[0]*(D+1)
        for k in range(1,D+1):
            d[k]=k*a[k]-sum(a[k-j]*d[j] for j in range(1,k))
        a[:]=d
    spectra=hadamard(vals)
    for row in spectra[1:]:
        for k in range(1,D+1):

            row[k]=Fraction(row[k],M*k)
    return spectra

def mask(s):
    return sum(1<<j for j in s)

if __name__=='__main__':
    state=[[int(i==k==0) for k in range(D+1)] for i in range(M)]
    for n in range(6):
        state=transfer(state)
        coeff=log_coeff(state)
        if n==4:
            prev=coeff
    assert all(prev[i][1:]==coeff[i][1:] for i in range(1,M))
    print('sites indexed by rows 012/345/678')
    for s in [(4,1,3,5),(1,3,5,7),(0,1,3,4),(0,2,6,8),(0,1,2,3)]:
        print(s,coeff[mask(s)][7:])
    for k in (7,8,9,10):
        print(k,Counter(r[k] for i,r in enumerate(coeff) if i.bit_count()==4 and not any(r[:k])))

