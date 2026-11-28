"""Fourier coefficients of horizontal bond perturbations on three finite patches."""
from collections import Counter
from itertools import combinations, product


def coefficients(nx, ny, order):
    vertices = list(product(range(nx), range(ny)))
    def bit(x,y):
        return 1 << vertices.index((x,y))
    edges = [(u,v) for u,v in combinations(vertices,2)
             if sum(abs(a-b) for a,b in zip(u,v))==1]
    masks = [bit(*u)^bit(*v) for u,v in edges]
    histogram = [Counter() for _ in range(order+1)]
    for k in range(order+1):
        for choice in combinations(masks,k):
            boundary = 0
            for m in choice:
                boundary ^= m
            histogram[k][boundary] += 1
    gain = [0]*(order+1)
    for w in set().union(*(h.keys() for h in histogram[:order//2+1]))-{0}:
        middle=set()
        for i,(x,y) in enumerate(vertices):
            if w>>i&1:
                middle.symmetric_difference_update(((x+1,y),(x-1,y),(x,y+1),(x,y-1)))
        if not middle.issubset(vertices):
            continue
        hw=sum(bit(*v) for v in middle)
        sign=(-1)**(w.bit_count()+sum((e&w)==e for e in masks))
        for i,j in product(range(1,order),repeat=2):
            if i+j>order: continue
            for k in range(order-i-j+1):
                gain[i+j+k]+=sign*histogram[i][w]*histogram[j][w]*histogram[k][hw]
    return gain


if __name__ == "__main__":
    for nx,ny in ((3,3),(4,3),(4,4),(5,3)):
        result=coefficients(nx,ny,6)
        interior=(nx-3)*(ny-2)+(ny-3)*(nx-2)
        assert result==[0]*6+[-interior]
        print((nx,ny),result)
