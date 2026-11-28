"""Minimal axial power, each of a transverse directions occurring twice.

The endpoints of each chord carry opposite signs. In a single axial layer,
a path returns to a previous site exactly when the intervening contiguous
interval contains both or neither end of every chord.
"""
from collections import Counter
from math import comb, factorial


def matchings(sites):
    if not sites:
        yield ()
        return
    first = sites[0]
    for k in range(1,len(sites)):
        for rest in matchings(sites[1:k]+sites[k+1:]):
            yield ((first,sites[k]),)+rest


def minimal_intervals(matching):
    n = 2*len(matching)
    partner = {i:j for pair in matching for i,j in [pair,pair[::-1]]}
    closed = []
    for length in range(2,n+1,2):
        for left in range(n-length+1):
            right = left+length-1
            if not all(left<=partner[j]<=right for j in range(left,right+1)): continue
            if any(left<=a and b<=right for a,b in closed): continue
            assert all(b<left or right<a for a,b in closed)
            closed.append((left,right))
    return closed


def coefficients(a):
    result = Counter()
    for pairing in matchings(tuple(range(2*a))):
        # If an interval [i,j] is monochromatic, j-i adjacent gaps vanish.
        sizes = {2*a:1}
        for i,j in minimal_intervals(pairing):
            tmp = Counter(sizes)
            for k,v in sizes.items(): tmp[k-(j-i)] -= v
            sizes = tmp
        result.update(sizes)
    return [result[k]*(2**a)*factorial(a) for k in range(2*a+1)]


def value(a,d):
    return sum(v*comb(d+k,k) for k,v in enumerate(coefficients(a)))


def eliminated(a):
    # Connected-diagram counts, via the rooted connected-chord recurrence.
    conn = [0,1]
    for n in range(2,a+1):
        conn.append((n-1)*sum(conn[j]*conn[n-j] for j in range(1,n)))
    # poly[m][h] = [z^h] C(z)^m, for marked minimal intervals.
    poly = [[1]+[0]*a]
    for m in range(1,a+1):
        poly.append([sum(poly[m-1][k-j]*conn[j] for j in range(1,k+1))
                     for k in range(a+1)])
    out = [0]*(2*a+1)
    for q in range(a+1):
        pairings = factorial(2*q)//(2**q*factorial(q))
        for m in range(a-q+1):
            out[2*q+m] += ((-1)**m*comb(2*q+m,m)*pairings*poly[m][a-q]
                            * (2**a)*factorial(a))
    return out


if __name__=='__main__':
    for a in range(1,6):
        c = coefficients(a)
        assert c == eliminated(a)
        print(a,c,[sum(v*comb(d+k,k) for k,v in enumerate(c)) for d in range(1,5)])
    for d in range(12):
        assert value(2,d) == d*(d+1)*(d*d+5*d+10)
