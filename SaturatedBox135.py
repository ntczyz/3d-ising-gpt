"""Even subgraphs of the open 3x3x3 cubic box containing all six root edges."""
from collections import defaultdict


def box_edges():
    edges = []
    for v in range(27):
        x, y, z = v % 3, v // 3 % 3, v // 9
        for coord, stride in ((x, 1), (y, 3), (z, 9)):
            if coord < 2:
                edges.append((v, v+stride))
    return edges


def frontier_coefficients():
    edges = box_edges()
    assert len(edges) == 54 and sum(13 in e for e in edges) == 6
    # Each partial edge set contributes once. No coefficient can exceed 2^54.
    slot = 55
    states = {0: 1}
    for v in range(27):
        for a,b in edges:
            if a != v:
                continue
            endpoint_mask = (1 << a) | (1 << b)
            nxt = defaultdict(int) if 13 in (a,b) else defaultdict(int, states)
            for s,poly in states.items():
                nxt[s ^ endpoint_mask] += poly << slot
            states = nxt
        states = {s:poly for s,poly in states.items() if not ((s >> v) & 1)}
    assert states.keys() == {0}
    word = states[0]
    coeff = [(word >> (slot*d)) % (1 << slot) for d in range(55)]
    assert word >> (55*slot) == 0
    assert sum(coeff) == (1 << 23) and all(n % 8 == 0 for n in coeff)
    return coeff


if __name__ == '__main__':
    coeff = frontier_coefficients()
    print('all coefficients', coeff)
    print('sum', sum(coeff), 'degrees not divisible by 16', [k for k,n in enumerate(coeff) if n % 16])
