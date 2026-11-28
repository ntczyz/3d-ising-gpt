"""All free checkerboard histories on an open 2x3 section, pinned endpoints."""
from itertools import product

N = 6
FULL = 2**N-1
BLACK = (0, 2, 4)
WHITE = (1, 3, 5)
W = sum(1 << j for j in WHITE)
H = FULL ^ W
EDGES = [(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
NEIGHBORS = {j: sum(1 << (b if j==a else a) for a,b in EDGES if j in (a,b))
             for j in BLACK}
# The full sum has at most 64^3 trajectories. Digits encode polynomial coefficients.
def monomial(e):
    return 1 << (20*e)


def interval(white, i, j):
    """Unrestricted pinned endpoints at layers i and j (white uniform there)."""
    flips = sum((white[t]^white[t-1]).bit_count() for t in range(i+1,j+1))
    value = monomial(flips)
    for site in BLACK:
        mask = NEIGHBORS[site]
        degree = mask.bit_count()
        a,b = (1,0) if white[i]==0 else (0,1)
        for t in range(i+1,j+1):
            f = (white[t]&mask).bit_count()
            a,b = (a+monomial(1)*b)*monomial(f), (monomial(1)*a+b)*monomial(degree-f)
        value *= a if white[j]==0 else b
    return value


def first_return(white):
    terminal = len(white)-1
    visits = {}
    for j in range(1,terminal+1):
        if white[j] in (0,W):
            visits[j] = interval(white,0,j)-sum(
                value*interval(white,i,j) for i,value in visits.items())
    return visits[terminal]


def physical(white):
    v = {0: 1}
    for t,w in enumerate(white[1:],1):
        states = [s for s in range(64) if s&W==w and s not in (0,FULL)]
        if t==len(white)-1:
            states = [0 if w==0 else FULL]
        out = {}
        for s in states:
            cut = sum(((s>>a)^(s>>b))&1 for a,b in EDGES)
            out[s] = sum(val*monomial((s^old).bit_count()+cut) for old,val in v.items())
        v = out
    return sum(v.values())


if __name__ == "__main__":
    choices = [s for s in range(64) if s&H==0]
    for end in (0,W):
        total = 0
        for mid in product(choices, repeat=3):
            white = (0,*mid,end)
            result = first_return(white)
            assert result == physical(white)
            total += result
        count = 0
        while total:
            count += total % (1<<20)
            total >>= 20
        assert count == 62**3
        print("endpoint",end,"visible histories",len(choices)**3,"paths",count)
