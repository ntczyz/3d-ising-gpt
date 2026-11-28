"""Independent low-q series of both parity Perron branches by row iteration."""
def cut(s, edges):
    return sum(((s >> a) ^ (s >> b)) & 1 for a, b in edges)


def branch(cuts, n, sign, order):
    full = (1 << n) - 1
    vacuum = [0]*(full+1)
    vacuum[0], vacuum[full] = 1, sign
    vectors, eigen = [vacuum], [1]
    for k in range(1, order+1):
        # V D times the already known jets by local 2x2 tensor passes.
        layers = [[vectors[j-cuts[s]][s] if 0 <= j-cuts[s] < k else 0
                   for s in range(full+1)] for j in range(k+1)]
        for b in range(n):
            for j in range(k, 0, -1):
                last = layers[j-1]
                layers[j] = [v+last[s ^ (1 << b)] for s,v in enumerate(layers[j])]
        out = layers[k]
        eigen.append(out[0])
        vectors.append([out[s]-sum(eigen[i]*vectors[k-i][s] for i in range(1,k+1))
                        for s in range(full+1)])
    return eigen


def check(rows, cols):
    n = rows * cols
    full = (1 << n) - 1
    edges = [(i, i+1) for i in range(n) if i % cols + 1 < cols]
    edges += [(i, i+cols) for i in range(n-cols)]
    cuts = [cut(s, edges) for s in range(full+1)]
    two = [s for s in range(full+1) if cuts[s] == 2]
    nest = sum((a & b) == a for a in two for b in two)
    corners = sum(s.bit_count() == 1 for s in two)
    expected = [1, 0, len(two), cuts.count(3), cuts.count(4)+nest-corners]
    plus, minus = (branch(cuts, n, sign, n+4) for sign in (1,-1))
    assert [a-b for a,b in zip(plus,minus)] == [0]*n + [2*x for x in expected]
    return expected


if __name__ == "__main__":
    for dims in [(2,3),(2,4),(3,3),(3,4)]:
        print(dims, check(*dims))
