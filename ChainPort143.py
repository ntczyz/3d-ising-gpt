"""Compare a contracted Walsh network against the original three-dimensional spin sum."""
from fractions import Fraction as F
from itertools import product
from math import prod


def explicit_graph(terminals, segments):
    edges, count = [], terminals
    for left, right, length in segments:
        internal = list(range(count, count + length - 1))
        count += length - 1
        path = [left, *internal, right]
        edges.extend(zip(path, path[1:]))
    return count, edges


def spin_sum(height, terminals, segments, sources, t, v):
    count, edges = explicit_graph(terminals, segments)
    bonds = [(height*x+k, height*y+k, t) for x,y in edges for k in range(height)]
    bonds += [(height*x+k, height*x+k+1, v) for x in range(count) for k in range(height-1)]
    bonds = [(1 << x | 1 << y, w.denominator, w.numerator) for x,y,w in bonds]
    flips = sum(s << (height*x) for x,s in enumerate(sources))
    total = 0
    for state in range(1 << (height*count)):
        value = prod(q-p if (state & b).bit_count()%2 else q+p for b,q,p in bonds)
        total += -value if (state & flips).bit_count()%2 else value
    return F(total, (1 << (height*count)) * prod(q for _,q,_ in bonds))


def contracted(height, terminals, segments, sources, t, v):
    size = 1 << height
    phi = [F(0)]*size
    for vertical in range(1 << (height-1)):
        phi[vertical ^ (vertical << 1)] += v**vertical.bit_count()
    diagonal = [t**a.bit_count() for a in range(size)]
    choices = []
    for _,_,length in segments:
        kernel = [[diagonal[i] if i == j else F(0) for j in range(size)] for i in range(size)]
        for _ in range(length-1):
            kernel = [[sum(kernel[i][k]*phi[k^j] for k in range(size))*diagonal[j]
                       for j in range(size)] for i in range(size)]
        choices.append([(i,j,value) for i,row in enumerate(kernel)
                        for j,value in enumerate(row) if value])
    total = F(0)
    for states in product(*choices):
        syndromes = list(sources)
        weight = 1
        for (left,right,_),(i,j,value) in zip(segments,states):
            syndromes[left] ^= i
            syndromes[right] ^= j
            weight *= value
        total += weight*prod(phi[s] for s in syndromes)
    return total


if __name__ == "__main__":
    cases = [
        (3, 4, [(0,1,2),(0,2,1),(0,3,1)], [0,0,0,0]),
        (3, 4, [(0,1,2),(0,2,1),(0,3,1)], [1,0,4,0]),
        (3, 1, [(0,0,4)], [5]),
        (2, 5, [(0,1,2),(0,2,1),(0,3,1),(0,4,1)], [0,3,0,1,2]),
    ]
    for h,n,segments,sources in cases:
        a = spin_sum(h,n,segments,sources,F(2,7),F(-1,3))
        b = contracted(h,n,segments,sources,F(2,7),F(-1,3))
        assert a == b and a != 0
        print(h, n, sources, a)
