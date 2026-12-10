"""Check the physical cubic source at rational longitudinal activities, before resonance."""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def rectangle(a, b):
    edges = [(i, i+1) for i in range(a*b) if (i+1) % a]
    edges += [(i, i+a) for i in range((b-1)*a)]
    return [(1 << i) | (1 << j) for i, j in edges]


def single_layer(edges):
    layer = [Counter({0: 1})] + [Counter() for _ in range(3)]
    for e in edges:
        for k in range(3, 0, -1):
            for mask, n in layer[k-1].items():
                layer[k][mask ^ e] += n
    return layer


def apply(row, vec):
    out = Counter()
    for edge_mask, multiplicity in row.items():
        for state, weight in vec.items():
            out[edge_mask ^ state] += multiplicity*weight
    return out


def direct(a, b, u):
    edges = rectangle(a, b)
    layer = single_layer(edges)
    # Compute the lower eigenvector components using their actual empty-row-normalized
    # transfer equations at generic u, without inserting the expected matching formulas.
    lower = [Counter({0: 1})]
    for k in (1, 2):
        out = Counter()
        for h in range(1, k+1):
            out.update(apply(layer[h], lower[k-h]))
        new = Counter()
        for state, value in out.items():
            if state:
                d = u**(state.bit_count()//2)
                new[state] = d*value/(1-d)
        lower.append(new)
    raw = Counter()
    for j in range(1, 4):
        raw.update(apply(layer[j], lower[3-j]))
    actual = {state: u*u*value for state,value in raw.items() if state.bit_count()==4}
    star = u*u*(1+4*u+u*u)/(1-u)**2
    wedge = u*u*(1+u)**2/(1-u)**2
    predicted = Counter()
    for e,f,g in combinations(edges, 3):
        state = e ^ f ^ g
        if state.bit_count() == 4:
            m = sum((x & y)==0 for x,y in ((e,f),(e,g),(f,g)))
            assert m in (0,2)
            predicted[state] += star if m==0 else wedge
    assert predicted == Counter(actual)


if __name__ == "__main__":
    for dimensions in ((2,2),(2,3),(3,3),(3,4),(4,4)):
        for u in (Fraction(1,5),Fraction(-2,3),Fraction(3,2)):
            direct(*dimensions,u)
    print("15 true finite-graph cubic sources checked over the rationals.")
