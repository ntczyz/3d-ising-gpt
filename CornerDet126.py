"""Direct finite slab transfer. Use rational exp(K) and exact integer arithmetic."""
from pathlib import Path
from tempfile import gettempdir
import sys
sys.path.append(str(Path(gettempdir()) / "ising-flint97"))
from flint import fmpz_mat, fmpq


def check(m, length, kx, ky, kz):
    N = m*length
    D = 1 << N
    width = 2*m
    area = 2*N
    states = 1 << area
    def addr(c, y): return c*length+y
    def plane_weight(s):
        h = sum(((s >> addr(c,y)) ^ (s >> addr(c+1,y))) & 1
                for c in range(width-1) for y in range(length))
        v = sum(((s >> addr(c,y)) ^ (s >> addr(c,y+1))) & 1
                for c in range(width) for y in range(length-1))
        return kx**(2*((width-1)*length-h))*ky**(2*(width*(length-1)-v))
    weight = list(map(plane_weight,range(states)))
    f = weight.copy()
    for _ in range(m-1):
        for i in range(area):
            bit = 1 << i
            for s in range(states):
                if s & bit: continue
                a,b = f[s], f[s|bit]
                f[s], f[s|bit] = kz**2*a+b, a+kz**2*b
        f = [a*b for a,b in zip(f,weight)]
    def reflect(s):
        return sum(((s>>addr(c,y)) & 1) << addr(m-1-c,y)
                   for y in range(length) for c in range(m))
    A = fmpz_mat([[f[reflect(i) | (j<<N)] for j in range(D)] for i in range(D)])
    norm = kx**(m*(width-1)*length)*ky**(m*width*(length-1))*kz**((m-1)*area)
    determinant = fmpq(A.det(),norm**D)
    sx = fmpq(kx**4-1,kx**2)
    sz = fmpq(kz**4-1,kz**2)
    exponent = N*(D//2)
    assert determinant == (sx**m*sz**(m-1))**exponent
    checker = sum(1 << addr(c,y) for c in range(m) for y in range(length) if (c+y)%2)
    dual = fmpz_mat([[(-1)**((i.bit_count()+j.bit_count())%2)*A[i^checker,j^checker]
                      for j in range(D)] for i in range(D)])
    gamma = (sx**m*sz**(m-1))**N
    identity = fmpz_mat([[int(i==j) for j in range(D)] for i in range(D)])
    assert A*dual == int(gamma*norm**2)*identity and (gamma*norm**2).denominator==1
    print(f"2m={width}, L={length}, depth={m}, exp(K)=({kx},{ky},{kz}): actual {D}x{D} determinant verified")


if __name__ == "__main__":
    for args in [(2,2,2,3,4),(2,2,2,5,4),(3,2,2,3,2),(2,3,3,2,4),(1,3,2,4,3)]:
        check(*args)

