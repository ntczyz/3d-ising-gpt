"""Four genuinely coplanar bottom ports in the complete free 3x3x2 box."""
from pathlib import Path
import json
import sympy as sp


def source_rows():
    edges = [(i, i+1) for i in range(9) if i % 3 < 2]
    edges += [(i, i+3) for i in range(6)]
    # Base exceeds the 2^33 total subsets of the entire box.
    base = 1 << 34
    row = [1]+[0]*511
    for a,b in edges:
        mask = (1 << a) | (1 << b)
        row = [old+base*row[s ^ mask] for s,old in enumerate(row)]
    def unpack(word):
        return [(word // base**j) % base for j in range(34)]
    def box(mask):
        return unpack(sum(a*row[m ^ mask]*base**m.bit_count() for m,a in enumerate(row)))
    ports = (3,1,5,7)
    masks = [0, (1<<3)|(1<<1), (1<<3)|(1<<5), sum(1<<i for i in ports)]
    return [box(s) for s in masks]


def cycle_basis_rows():
    # An independent check: 17-edge spanning-tree lift for each of the
    # four source sets, followed by all 2^16 fundamental-cycle combinations.
    edges = []
    for v in range(18):
        for coord, limit, stride in ((v%3,2,1),(v//3%3,2,3),(v//9,1,9)):
            if coord < limit:
                edges.append((v,v+stride))
    tree = [None]*18
    tree[0] = 0
    rest = []
    for i,(v,w) in enumerate(edges):
        if tree[w] is None:
            tree[w] = tree[v] ^ (1 << i)
        else:
            rest.append((i,v,w))
    basis = [tree[v] ^ tree[w] ^ (1 << i) for i,v,w in rest]
    assert len(basis)==16 and len(edges)==33
    masks = [0,tree[3]^tree[1],tree[3]^tree[5],tree[3]^tree[1]^tree[5]^tree[7]]
    result = [[0]*34 for _ in masks]
    cycle = 0
    for j in range(1 << 16):
        if j:
            cycle ^= basis[(j & -j).bit_length()-1]
        for row, source in zip(result,masks):
            row[(source ^ cycle).bit_count()] += 1
    return result


def main():
    z = sp.symbols('z')
    sums = source_rows()
    assert sums == cycle_basis_rows()
    D,A,B,T = [sum(c*z**i for i,c in enumerate(row)) for row in sums]
    residual = sp.Poly(D*T+B**2-2*A**2,z)
    print(sp.factor(residual.as_expr()))
    assert all(sum(row)==2**16 for row in sums)
    output = dict(ports=[3,1,5,7], sources=['vacuum','adjacent','opposite','four'],
                  rows=sums, residual_ascending=list(map(int,reversed(residual.all_coeffs()))))
    path = Path(__file__).with_suffix('.json')
    path.write_text(json.dumps(output,indent=2)+'\n',encoding='utf8')


if __name__ == '__main__':
    main()
