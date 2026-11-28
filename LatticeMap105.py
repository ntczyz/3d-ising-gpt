"""Exact cycle-code weight spectra of free, reflection-symmetric boxes."""
from collections import Counter
from itertools import product


def spectra(y_radius,z_radius):
    vertices = list(product(range(2),range(-y_radius,y_radius+1),range(-z_radius,z_radius+1)))
    root = vertices[0]
    parent = {root:0}
    cycles = []
    edges = []
    # Tree path from the lexicographic root to every vertex as a bitset.
    for v in vertices:
        for axis in range(3):
            w = list(v)
            w[axis] -= 1
            w = tuple(w)
            if w not in parent:
                continue
            e = 1 << len(edges)
            edges.append((w,v))
            if v not in parent:
                parent[v] = parent[w] ^ e
            else:
                cycles.append(parent[v] ^ parent[w] ^ e)
    source = parent[0,0,0] ^ parent[1,0,0]
    den,num = Counter(),Counter()
    configuration = 0
    for k in range(1<<len(cycles)):
        if k:
            configuration ^= cycles[(k & -k).bit_length()-1]
        den[configuration.bit_count()] += 1
        num[(configuration^source).bit_count()] += 1
    return num,den


def multiply(a,b):
    result = Counter()
    for i,v in a.items():
        for j,w in b.items():
            result[i+j] += v*w
    return result


if __name__ == "__main__":
    a,b = spectra(1,1)
    c,d = spectra(1,0)
    # Cross multiply C3-2C2+t. The denominator has integer coefficients
    # and constant 1, so divisibility applies to the entire formal series.
    residual = multiply(a,d)
    for k,v in multiply(b,c).items():
        residual[k] -= 2*v
    den = multiply(b,d)
    for k,v in den.items():
        residual[k+1] += v
    assert all(v%8 == 0 for v in residual.values())
    series = []
    for k in range(16):
        series.append(residual[k]-sum(den[i]*series[k-i] for i in range(1,k+1)))
    print("cycle configurations in tube:",sum(b.values()))
    print("mixed residual, odd orders 1 through 15:",series[1::2])
