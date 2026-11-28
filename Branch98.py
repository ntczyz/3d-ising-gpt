"""Find modular smooth double-root and (d-1)-cycle certificates."""
import csv
from pathlib import Path
from tempfile import gettempdir
import sys
sys.path.append(str(Path(gettempdir()) / "ising-flint97"))
from flint import nmod_poly
from sympy import primerange


def read(n):
    with Path(__file__).with_name(f"Tube{n}x2-97.csv").open() as src:
        rows = csv.reader(src)
        next(rows)
        return [tuple(map(int, row)) for row in rows]


def run(n):
    rows = read(n)
    d = max(j for i, j, c in rows)
    height = max(i for i, j, c in rows)
    branch = cycle = None
    for p in primerange(5, 1200):
        p = int(p)
        groups = [[] for _ in range(d+1)]
        for i, j, c in rows:
            if c % p:
                groups[j].append((i, c % p))
        for q in range(1, (p+1)//2):
            t = q*q % p
            powers = [pow(t, i, p) for i in range(height+1)]
            f = nmod_poly([sum(a*powers[i] for i,a in g) % p for g in groups], p)
            gcd = f.gcd(f.derivative())
            if branch is None and gcd.degree() == 1:
                y = int(-gcd[0]) % p
                slope = sum(c*i*powers[i-1]*pow(y,j,p) for i,j,c in rows if i) % p
                if slope and f.derivative().derivative()(y):
                    branch = (p,q,t,y,slope)
                    print(n, "branch", branch, flush=True)
            if cycle is None and gcd.degree() == 0:
                fac = f.factor()[1]
                if sorted(h.degree() for h,e in fac) == [1,d-1]:
                    cycle = (p,q,t,int(-next(h for h,e in fac if h.degree()==1)[0])%p)
                    print(n, "cycle", cycle,flush=True)
            if branch and cycle:
                return branch,cycle
    raise ValueError(n)


if __name__ == "__main__":
    for n in [4,5]:
        run(n)
