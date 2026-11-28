"""Independent modular free-boundary transfer and Berlekamp--Massey check.

Run python Ports35.py 4 5 6 7. The exact symbolic proof is in Ports35.md.
"""
import math
import sys
import numpy as np


def linear_complexity(s, prime):
    coeff, backup = [1], [1]
    length, shift, prev = 0, 1, 1
    for n, x in enumerate(s):
        delta = (x + sum(coeff[i] * s[n-i] for i in range(1, length+1))) % prime
        if not delta:
            shift += 1
            continue
        old = coeff[:]
        factor = delta * pow(prev, -1, prime) % prime
        coeff.extend([0] * max(0, len(backup)+shift-len(coeff)))
        for i, a in enumerate(backup):
            coeff[i+shift] = (coeff[i+shift]-factor*a) % prime
        if 2*length <= n:
            length, backup, prev, shift = n+1-length, old, delta, 1
        else:
            shift += 1
    return length


def check(w, prime=65521):
    size = 4**w
    mask = (size-1)//3
    bits = [( ((x^(x>>1)) & mask).bit_count()
              + ((x^(x>>2)) & ((1<<(2*w-2))-1)).bit_count()) for x in range(size)]
    d = np.array([pow(2,3*w-2-h,prime) for h in bits], dtype=np.int64)
    v = np.ones(size, dtype=np.int64)
    bound = (math.comb(2*w,w)+2**w)//2
    moments = []
    for n in range(2*bound+2):
        x = (v*d) % prime
        moments.append(int(x.sum()) % prime)
        for j in range(2*w):
            a,b=np.moveaxis(x.reshape(-1,2,1<<j),1,0)
            old=a.copy()
            a[:]=2*old+b
            b[:]=old+2*b
        v=x % prime
    degree=linear_complexity(moments,prime)
    print(f'W={w} q=1/2 p={prime} proved upper={bound} modular linear complexity={degree}',flush=True)


if __name__ == '__main__':
    for width in map(int,sys.argv[1:] or [4,5,6,7]):
        check(width)
