"""Exact constrained Haar trace moments via two alternating blocks of integer walkers."""
from collections import defaultdict
from math import comb, factorial
from pathlib import Path
import json


def balanced_blocks(r):
    return (r, r) if r % 2 else (r-1, r+1)


def gaussian(j):
    return factorial(2*j)*2**j//factorial(j)


def first_deviation(r):
    p, _ = balanced_blocks(r)
    return 2*comb(2*r,p) - (comb(2*r,r) if r%2 == 0 else 0)


def moments(r, last):
    p, q = balanced_blocks(r)
    n = p+q
    zero = (0,)*n
    layer = {zero:1}
    answer = [1]
    for h in range(1, last+1):
        following = defaultdict(int)
        for point, value in layer.items():
            for i in range(n):
                for sign in (1,-1):
                    shifted = point[i]+sign
                    if sign>0 and i not in (0,p) and point[i-1]<shifted:
                        continue
                    if sign<0 and i not in (p-1,n-1) and point[i+1]>shifted:
                        continue
                    changed = point[:i]+(shifted,)+point[i+1:]
                    following[changed] += value
        layer = following
        answer.append(sum(layer.get((ell,)*n, 0) for ell in range(-(h//n),h//n+1)))
    return answer


def main():
    records = []
    for r in range(1,6):
        seq = moments(r, max(2*r,10 if r<=3 else 2*r))
        assert all(v==0 for v in seq[1::2])
        assert all(seq[2*j]==gaussian(j) for j in range(r))
        diff = seq[2*r]-gaussian(r)
        assert diff == first_deviation(r)
        if r==1:
            assert all(v==4**j*comb(2*j,j) for j,v in enumerate(seq[::2]))
        p,q = balanced_blocks(r)
        records.append(dict(r=r,p=p,q=q,dimension=p*p+q*q-1,
                            even_moments=seq[::2],first_difference=diff))
        print(r,seq[::2],"first difference",diff)
    Path(__file__).with_suffix(".json").write_text(json.dumps(records,indent=2)+"\n",encoding="utf8")


if __name__ == "__main__":
    main()
