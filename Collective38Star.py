"""Exact free-end 3x3 open transverse section, through degree seven in tanh K."""
from fractions import Fraction

sites = 9
cap = 7
bonds = [(1 << i) | (1 << j) for i in range(sites)
         for j in (i+1, i+3) if j < sites and (j == i+3 or i//3 == j//3)]
star = sum(1 << i for i in (4, 3, 5, 1))
state = [[int(s == k == 0) for k in range(cap+1)] for s in range(1 << sites)]
for depth in range(1, 5):
    for e in bonds:
        state = [[row[0]] + [row[k]+state[s ^ e][k-1] for k in range(1, cap+1)]
                 for s, row in enumerate(state)]
    state = [[row[k-s.bit_count()] if k >= s.bit_count() else 0 for k in range(cap+1)]
             for s, row in enumerate(state)]
    values = [row[:] for row in state]
    for j in range(sites):
        for i in range(1 << sites):
            if i & (1 << j):
                continue
            p = i ^ (1 << j)
            a, b = values[i], values[p]
            values[i] = [v+w for v,w in zip(a,b)]
            values[p] = [v-w for v,w in zip(a,b)]
    sums = [0]*(cap+1)
    for i, a in enumerate(values):
        assert a[0] == 1
        logder = [0]*(cap+1)
        for k in range(1,cap+1):
            logder[k] = k*a[k]-sum(logder[j]*a[k-j] for j in range(1,k))
            sums[k] += (-1)**((i & star).bit_count())*logder[k]
    coeffs = [Fraction(sums[k], k*(1 << sites)) for k in range(1,cap+1)]
    assert coeffs == [0]*6+[-2]
    print(depth, list(map(int,coeffs)))
