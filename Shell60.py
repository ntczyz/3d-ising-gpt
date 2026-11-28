"""Independent physical free-box Hankel minors; q=1/2 modulo 1009."""
P = 1009
Q = pow(2, -1, P)


def free_minor(rows, cols):
    n = rows * cols
    edges = [(i, i + 1) for i in range(n) if i % cols + 1 < cols]
    edges += [(i, i + cols) for i in range(n - cols)]
    levels = [sum(((s >> a) ^ (s >> b)) & 1 for a, b in edges)
              for s in range(1 << n)]
    r = len(set(levels))
    weight = [pow(Q, e, P) for e in levels]
    v = weight[:]
    moments = []
    for _ in range(2 * r - 1):
        moments.append(sum(v) % P)
        for bit in range(n):
            step = 1 << bit
            for k in range(0, len(v), 2 * step):
                for i in range(k, k + step):
                    a, b = v[i], v[i + step]
                    v[i], v[i + step] = (a + Q*b) % P, (b + Q*a) % P
        v = [a*b % P for a, b in zip(weight, v)]
    matrix = [moments[i:i+r] for i in range(r)]
    det = 1
    for i in range(r):
        j = next((j for j in range(i, r) if matrix[j][i]), None)
        if j is None:
            return r, 0
        if j != i:
            matrix[i], matrix[j] = matrix[j], matrix[i]
            det = -det
        pivot = matrix[i][i]
        det = det * pivot % P
        for row in matrix[i+1:]:
            c = row[i] * pow(pivot, -1, P) % P
            for k in range(i, r):
                row[k] = (row[k] - c * matrix[i][k]) % P
    return r, det


if __name__ == "__main__":
    for dims in [(2, 2), (2, 3), (2, 4), (3, 3), (3, 4)]:
        print(dims, free_minor(*dims))
