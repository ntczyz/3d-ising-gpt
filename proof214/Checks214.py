"""Independent controls of the pressure window and two-scale algebra.

Use exact rational arithmetic. The torus test has all 3^3 vertices and counts
every configuration. No coefficient of large order is called an infinite-volume
coefficient. The chain test uses the analytic transfer eigenvalue in one dimension.
"""
from fractions import Fraction as Q
from math import comb
from collections import Counter


def census3():
    # The three planes form a triangle. In each coordinate fibre a nonconstant
    # triple contributes exactly one unit of cut cost (half the number of flips).
    lines = [sum(1 << (3*i+j) for i in range(3)) for j in range(3)]
    lines += [7 << (3*i) for i in range(3)]
    planes = range(512)
    pop = [i.bit_count() for i in planes]
    cost = [sum(0 < (i & line).bit_count() < 3 for line in lines) for i in planes]
    # The 3x3 plane is K3 square K3. Independent row and column permutations
    # and transpose reduce only the first plane. Other two planes are unrestricted.
    from itertools import permutations
    perms = list(permutations(range(3)))
    images = [[3*a[i]+b[j] for i in range(3) for j in range(3)]
              for a in perms for b in perms]
    images += [[p[3*j+i] for i in range(3) for j in range(3)] for p in images]
    reps = Counter()
    for s in planes:
        group = {sum(1 << v for j, v in enumerate(p) if s >> j & 1) for p in images}
        assert all(pop[b] == pop[s] and cost[b] == cost[s] for b in group)
        reps[min(group)] += 1
    c = [[0]*28 for _ in range(28)]
    for a, mult in reps.items():
        for b in planes:
            ab = a ^ b
            k = pop[a]+pop[b]
            u = cost[a]+cost[b]
            for d in planes:
                c[k+pop[d]][u+cost[d]+pop[ab | (a ^ d)]] += mult
    assert c == c[::-1] and [sum(t) for t in c] == [comb(27,k) for k in range(28)]
    assert c[1][3] == 27 and c[2][5] == 81 and c[2][6] == comb(27,2)-81
    print("Torus count",sum(map(sum,c)),"plane orbits",len(reps),"all cut and flip checks OK")
    return c


def field_polynomial(c, x):
    return [sum((t*x**j for j,t in enumerate(row) if t), Q(0)) for row in c]


def logbounds(x):
    assert x >= 1
    def core(y):
        z = (y-1)/(y+1)
        assert 0 <= z <= Q(1,3)
        m = 30
        a = 2*sum(z**(2*i+1)/(2*i+1) for i in range(m))
        return a, a+2*z**(2*m+1)/((2*m+1)*(1-z*z))
    m = 0
    while x >= 2:
        m += 1
        x /= 2
    return tuple(a+m*b for a,b in zip(core(x), core(Q(2))))


def mass(n):
    return Q(2*n+1,2*n*(n+1))


def upper(u, n):
    return mass(n)+sum(Q((n-j)*(n+1-j),n*(n+1)*j)*u[j] for j in range(1,n))


def dual(u, n):
    v, w = upper(u,n), upper(u,2*n)
    t, s = mass(n), mass(2*n)
    return (t*w-s*v)/(t-s), (v-w)/(t-s)


def block(u, n):
    return 1-2*sum(Q(n-j,n)*u[j] for j in range(1,n))


def check_torus(c, x, top=128):
    w = field_polynomial(c, x)
    u = [Q(0)]
    for n in range(1,2*top+1):
        v = Q(n,27)*w[n] if n <= 27 else 0
        u.append(v-sum(u[n-j]*w[j] for j in range(1,min(n-1,27)+1)))
    assert u[1] == x**3 and u[2] == 6*x**5-7*x**6
    lo,hi = [s/27 for s in logbounds(sum(w))]
    out = []
    for n in (2,4,8,16,32,64,128):
        r = Q(n-1,n)
        f = [t*r**j for j,t in enumerate(w)]
        m = 1-2*sum(i*t for i,t in enumerate(f))/(27*sum(f))
        J = 1-r**(2*n)-2*sum(r**j*(1-r**(2*(n-j)))*u[j] for j in range(1,n))
        assert 0 <= m <= 4*J and J <= Q(9,4)*m
        assert 0 <= block(u,n) <= Q(5,2)*m
        p,b = dual(u,n)
        assert upper(u,n)-min(Q(5,2),10*J)*mass(n) <= lo <= hi <= upper(u,n)
        t = sum(block(u,j)/(j*j-1) for j in range(n+1,2*n+1))
        assert b*(mass(n)-mass(2*n)) == t and 0 <= b <= Q(5,2)*m
        assert p == upper(u,2*n)-b*mass(2*n)
        out.append((n,float(upper(u,n)-lo),float(p-lo),float(b)))
    print("torus x =", x, "P in", tuple(map(float,(lo,hi))),
          "N, upper error, extrapolated error, magnetic estimate", out[2::2])


def chain(x, top, mixture=Q(0)):
    # 1D transfer eigenvalue gives M(r)=(1-r)/sqrt(1-2*(1-2*x)*r+r^2).
    # The artificial mixture adds uniform measure on the circle.
    a = 1-2*x
    P = [Q(1),a]
    for k in range(1,2*top):
        P.append(((2*k+1)*a*P[-1]-k*P[-2])/(k+1))
    u = [Q(0)]+[(1-mixture)*(P[k-1]-P[k])/2 for k in range(1,2*top+1)]
    p,b = dual(u, top)
    assert block(u, top) == mixture+(1-mixture)*sum(P[:top])/top
    assert b*(mass(top)-mass(2*top)) == sum(
        (mixture+(1-mixture)*sum(P[:n])/n)/(n*n-1) for n in range(top+1,2*top+1))
    return p,b


if __name__ == "__main__":
    c = census3()
    for x in (Q(1),Q(1,2),Q(2,5),Q(1,32)):
        check_torus(c,x)
    for n in (4,8,16,32,64,128):
        assert chain(Q(0),n) == (0,1)
        m = Q(3,7)
        p,b = chain(Q(1),n,m)
        lo,hi = logbounds(Q(2))
        err = (1-m)/(n+1)
        assert abs(b-m) <= err and (1-m)*hi-err/n <= p <= (1-m)*lo+err/n
        _,diag = chain(Q(1,n**4),n)
        assert 1-Q(4,n*n) <= diag <= 1
        print("N",n,"ordered mixture m=3/7",float(b),"chain x=N^-4 m=0",float(diag))
    print("All inequalities verified with rational endpoints. Printed decimals for display only.")
