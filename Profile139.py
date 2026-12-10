"""Independent single-copy and earliest-maximum checks for unequal interface powers."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, reduce
from itertools import combinations, product
from math import factorial, prod
from operator import xor

from BulkFour139 import edges


def jumps(profile):
    return [b-a for a,b in zip((0,)+profile, profile+(0,))]


def unimodal(profile):
    if not any(profile):
        return False
    peak = profile.index(max(profile))
    return (all(x <= y for x,y in zip(profile[:peak], profile[1:peak+1])) and
            all(x >= y for x,y in zip(profile[peak:], profile[peak+1:])))


def multiplicity(profile):
    b = max(profile)
    return factorial(b)**2 // prod(factorial(abs(j)) for j in jumps(profile))


@cache
def matching_log(a, b, degree):
    unit = [1]
    es = edges(a,b)
    for d in range(1, degree+1):
        v = Counter()
        for selected in combinations(es,d):
            mask = reduce(xor, selected, 0)
            if mask.bit_count() == 2*d:
                v[mask] += 1
        unit.append(sum(q*q for q in v.values()))
    deriv = [0]
    for d in range(1, degree+1):
        deriv.append(d*unit[d] - sum(deriv[j]*unit[d-j] for j in range(1,d)))
    return Fraction(deriv[-1], degree)


@cache
def single_copy(a, b, m, peak, max_h):
    graph_edges = edges(a,b)
    caps = defaultdict(Counter)
    for h in range(min(len(graph_edges), max_h)+1):
        for subset in combinations(graph_edges,h):
            caps[reduce(xor,subset,0)][h] += 1
    masks = [s for s in range(1 << (a*b)) if s.bit_count()%2 == 0 and
             s.bit_count() <= 2*peak]
    terms = {(0, (), 0):1}
    for step in range(m+1):
        nxt = defaultdict(int)
        for (current,profile,h), count in terms.items():
            for target in masks if step<m else [0]:
                sew = profile+(target.bit_count()//2,) if step<m else profile
                for add, mult in caps[current ^ target].items():
                    if h+add <= max_h:
                        nxt[target,sew,h+add] += mult*count
        terms = nxt
    return [(sew,h,c) for (_,sew,h),c in terms.items() if h]


def direct(a,b,profile,h):
    terms = single_copy(a,b,len(profile),max(profile),h)
    @cache
    def coeff(left, degree, target):
        if left == 0:
            return int(degree==0 and not any(target))
        return sum(w*coeff(left-1,degree-d,tuple(y-x for x,y in zip(s,target)))
                   for s,d,w in terms if d <= degree - 2*(left-1) and
                   all(x<=y for x,y in zip(s,target)))
    return sum(Fraction((-1)**(p-1),p)*coeff(p,h,profile) for p in range(1,h//2+1))


def finite_sum_weights(ws, b):
    listed = sum(multiplicity(p)*prod(w**k for w,k in zip(ws,p))
                 for p in product(range(b+1), repeat=len(ws))
                 if max(p)==b and unimodal(p))
    peak_sum = 0
    for j,w in enumerate(ws):
        left = sum(prod(ws[i:j+1]) for i in range(j+1))
        right = sum(prod(ws[j+1:i+1]) for i in range(j,len(ws)))
        peak_sum += (left**b-(left-w)**b)*right**b
    assert peak_sum == listed


def valley(a,b):
    vertices = range(a*b)
    adj = {v:set() for v in vertices}
    for e in edges(a,b):
        x,y = [v for v in vertices if e & (1<<v)]
        adj[x].add(y)
        adj[y].add(x)
    total = 0
    for x,y in combinations(vertices,2):
        n3 = sum(z in adj[y] and len({x,f,z,y}) == 4
                 for f in adj[x] for z in adj[f])
        total += (n3 - (len(adj[x])+len(adj[y])-1)*(y in adj[x]))**2
    return total


def all_minimum(a,b,weights,h):
    """Sum all minimum sectors at t-degree h in two independent ways."""
    m = len(weights)
    es = edges(a,b)
    match = Counter({0:1})
    for edge in es:
        for q,n in list(match.items()):
            if not q & edge:
                match[q | edge] += n
    masks = [q for q in range(1<<(a*b)) if q.bit_count()%2==0]
    sign_total = 0
    for signs in product((-1,0,1),repeat=m+1):
        state = {(0,0):1}
        for j,sign in enumerate(signs):
            nxt = Counter()
            for (u,order),c in state.items():
                for v in masks if j<m else [0]:
                    diff = u ^ v
                    if u==v or (sign==1 and not u & ~v) or (sign==-1 and not v & ~u):
                        degree = order + diff.bit_count()//2
                        if degree <= h and diff in match:
                            w = weights[j]**(v.bit_count()//2) if j<m else 1
                            nxt[v,degree] += c*match[diff]*w
            state = nxt
        ds = [0]
        for n in range(1,h+1):
            ds.append(n*state[0,n] - sum(ds[q]*state[0,n-q] for q in range(1,n)))
        sign_total += (-1)**signs.count(0) * Fraction(ds[h],h)
    reference = sum(direct(a,b,p,h)*prod(w**k for w,k in zip(weights,p))
                    for p in product(range(h//2+1),repeat=m)
                    if sum(abs(x) for x in jumps(p))==h)
    assert sign_total == reference, (sign_total,reference)
    return sign_total


if __name__ == "__main__":
    checked = 0
    for p in product(range(3),repeat=4):
        if unimodal(p):
            assert direct(2,2,p,2*max(p)) == multiplicity(p)*matching_log(2,2,max(p))
            checked += 1
    for b in range(1,5):
        finite_sum_weights((2,3,5,7), b)
    for p in [(1,2,1),(1,2,2,1),(1,2,3,2)]:
        observed = direct(2,2,p,2*max(p))
        assert observed == multiplicity(p)*matching_log(2,2,max(p))
        print("2x2, profile",p,"first coefficient",observed)
    print(checked,"four-interface profiles; weighted earliest peak formula up to b=4")
    for a,b in [(2,2),(2,3)]:
        v = valley(a,b)
        assert direct(a,b,(2,1,2),6) == v
        assert direct(a,b,(1,2,1,2,1),6) == 4*v
        print("valley coefficients", (a,b), v, 4*v)
    assert valley(4,4)-2*valley(3,4)+valley(3,3) == 88
    print("all minimum profiles, weights (2,3,5), t-grade 6",
          all_minimum(2,2,(2,3,5),6))
