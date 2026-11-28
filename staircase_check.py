"""Exact open-box comparison of spin enumeration and staircase elimination."""
from fractions import Fraction
from itertools import product
from math import log

q = Fraction(5, 4)  # exp(K)
vertices = list(product(range(3), range(2), range(2)))
directions = [(0, 0, 1), (1, 0, 0), (0, 1, 0)]
edges = [(p, r) for p in vertices for r in vertices
         if tuple(b-a for a, b in zip(p, r)) in directions]

def colour(p):
    x, y, z = p
    shift = sum(n % 3 for n in range(x+y+z))
    return (x+2*y-shift) % 3

active = {p for p in vertices if colour(p) == 0}
rest = sorted(set(vertices)-active)
succ = {p:r for p,r in edges if p in active and r in active}
chains = []
for start in sorted(active-set(succ.values())):
    chain = [start]
    while chain[-1] in succ:
        chain.append(succ[chain[-1]])
    chains.append(chain)
assert sorted(p for c in chains for p in c) == sorted(active)

def conditional(s, memory):
    weight = q**sum(s[p]*s[r] for p,r in edges if p in s and r in s)
    for chain in chains:
        fields = [sum(s[r] for r in rest if (p,r) in edges or (r,p) in edges)
                  for p in chain]
        weight *= 2*(q+1/q)**(len(chain)-1)
        for i,h in enumerate(fields):
            ratio = Fraction(1)
            for past in fields[max(0,i-memory):i]:
                x = ratio*q**(2*past)
                ratio = (q*q*x+1)/(x+q*q)
            weight *= (q**h*ratio+q**(-h))/(1+ratio)
    return weight

if __name__ == '__main__':
    exact = 0
    for spins in product((-1,1), repeat=len(vertices)):
        s = dict(zip(vertices,spins))
        exact += q**sum(s[p]*s[r] for p,r in edges)
    for m in range(max(map(len,chains))):
        value = sum(conditional(dict(zip(rest,spins)),m)
                    for spins in product((-1,1), repeat=len(rest)))
        error = abs(log(value/exact))/len(vertices)
        bound = len(active)/len(vertices)*log(1+(q*q-1)*((q*q-1)/(q*q+1))**m)
        assert error <= bound
        print(f'm={m} error/site={error:.10g} bound={bound:.10g}')
    assert value == exact
