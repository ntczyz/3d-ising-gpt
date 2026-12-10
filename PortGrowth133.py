"""Exact mod-prime tests of the uniform cubic-box even-graph partition sequence."""
import csv
from pathlib import Path

import numpy as np


def section(height, width):
    return [(v, u) for v in range(height * width)
            for u in ([v + 1] if v % width + 1 < width else [])
            + ([v + width] if v // width + 1 < height else [])]


def vacuum_sequence(height, width, t, prime, last):
    # The top bit is determined by even parity, so retain only the lower bits.
    n = height * width
    ids = np.arange(1 << (n - 1), dtype=np.int32)
    parity_mask = len(ids) - 1
    weights = np.array([pow(t, k + k % 2, prime) for k in range(n)], dtype=np.int32)
    diagonal = weights[np.fromiter((int(i).bit_count() for i in ids), dtype=np.int32)]
    flips = [((1 << v) ^ (1 << u)) & parity_mask for v, u in section(height, width)]
    vector = np.zeros_like(ids)
    vector[0] = 1
    values = [1]
    for _ in range(last):
        for flip in flips:
            vector = (vector + t * vector[ids ^ flip]) % prime
        vector = (diagonal * vector) % prime
        values.append(int(vector[0]))
    return values


def hankel_det(values, size, prime):
    rows = [values[i:i + size] for i in range(size)]
    det = 1
    for j in range(size):
        pivot = next((k for k in range(j, size) if rows[k][j] % prime), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[pivot], rows[j] = rows[j], rows[pivot]
            det = -det
        value = rows[j][j]
        det = det * value % prime
        inverse = pow(value, -1, prime)
        for k in range(j + 1, size):
            factor = rows[k][j] * inverse % prime
            rows[k] = [(x - factor * y) % prime for x, y in zip(rows[k], rows[j])]
    return det


def spin_check(dims, t, prime):
    h, w, d = dims
    n = h * w
    edges = [(i + layer*n, j + layer*n) for layer in range(d) for i,j in section(h,w)]
    edges += [(i, i+n) for i in range(n*(d-1))]
    total = 0
    for state in range(1 << (n*d)):
        broken = sum(((state >> i) ^ (state >> j)) & 1 for i,j in edges)
        total += pow(1-t, broken, prime) * pow(1+t, len(edges)-broken, prime)
    return total * pow(2, -n*d, prime) % prime


if __name__ == "__main__":
    p = 1009
    t = pow(2, -1, p)
    reference = vacuum_sequence(2, 2, t, p, 3)
    assert reference == [1] + [spin_check((2, 2, d), t, p) for d in (1, 2, 3)]
    with Path(__file__).with_suffix(".csv").open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["height", "width", "prime", "t_mod_prime", "minor_size", "hankel_det"])
        for w in range(2, 11):
            values = vacuum_sequence(2, w, t, p, 2*w)
            row = [2, w, p, t, w+1, hankel_det(values, w+1, p)]
            writer.writerow(row)
            print(*row, flush=True)
