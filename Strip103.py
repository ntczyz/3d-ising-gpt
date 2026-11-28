"""Compare the summed 1D run kernel with Ising edge parity in finite boxes."""
from functools import cache
from math import comb

from Apex102 import marked_graphs


@cache
def runs(slots, shift, degree):
    if slots == 0:
        return int(shift == 0 and degree == 0)
    return sum(runs(slots-1, shift-h, degree-abs(h))
               for h in range(-degree, degree+1))


def predicted(d, m, n, degree):
    total = 0
    for k in range(d):
        j = d-1-k
        choices = comb(n+k, n) * comb(n+j, n)
        total += choices * sum(runs(n+k+1, m, q) * runs(n+j+1, m, degree-q)
                               for q in range(degree+1))
    return total


if __name__ == "__main__":
    for d, m, n, back in [(1,1,1,2), (2,1,0,3), (1,0,1,4), (2,0,1,2),
                           (1,2,1,3), (2,1,1,2)]:
        expected = predicted(d, m, n, 2*(m+back))
        actual = marked_graphs(d, m, n, detour=back)
        assert actual == expected, (d, m, n, back, actual, expected)
        print(d, m, n, back, actual)
    # Sum over actual axial separations and column positions at uniform t.
    order = 18
    response = [0]*(order+1)
    for power in range(1, order+1):
        for d in range(1,power+1):
            for n in range((power-d)//2+1):
                ydeg = power-d-2*n
                for m in range(ydeg//2+1):
                    response[power] += (1 if m == 0 else 2)*predicted(d,m,n,ydeg)
    def mul(a,b):
        return [sum(a[i]*b[k-i] for i in range(k+1)
                    if i<len(a) and k-i<len(b)) for k in range(order+1)]
    norm = [1]+[2*v for v in response[1:]]
    rad = mul([1,-2,1,2],[1,-2,1,2])
    rad[2] -= 4
    assert mul(mul(norm,norm),rad) == mul([1,0,-1],[1,0,-1])
    print("uniform",response)
