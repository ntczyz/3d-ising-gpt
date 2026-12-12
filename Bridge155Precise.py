"""High precision check of the small singular directions lost in binary64."""
from decimal import Decimal as D, getcontext, localcontext
from pathlib import Path
from math import prod
import json


def vertical(x, t, n):
    a, b = (1+t)/2, (1-t)/2
    for bit in range(n):
        h = 1 << bit
        for j in range(len(x)):
            if not j & h:
                v, w = x[j], x[j+h]
                x[j], x[j+h] = a*v+b*w, b*v+a*w
    return x


def degree(x, width, length):
    return sum(1-2*((x>>i ^ x>>j)&1)
               for i in range(width*length)
               for j in ([i+1] if i%width+1<width else [])+
                         ([i+width] if i+width<width*length else []))


def plane(t, W, L):
    edges = (W-1)*L + W*(L-1)
    d = [degree(x,W,L) for x in range(1 << (W*L))]
    return [(1+t)**((edges+a)//2)*(1-t)**((edges-a)//2) for a in d]


def principal(t, W, L):
    n = W*(L+1)
    d = plane(t,W,L+1)
    x = [D(1)]*len(d)
    # The power method is restricted exactly to the spin-even subspace.
    for it in range(2000):
        y = vertical([a*b for a,b in zip(d,x)],t,n)
        z = [a/y[0] for a in y]
        e = max(abs(a-b) for a,b in zip(x,z))
        x = z
        if e < D(10)**(6-getcontext().prec):
            return x, it, e
    raise ValueError((W,L,t,it,e))


def columns(t,W,L,h):
    n = W*L
    d = plane(t,W,L)
    M, N = 1 << W, 1 << n
    def link(b,c):
        k = (b^c).bit_count()
        return (1+t)**(W-k)*(1-t)**k
    contact = [[d[i]*link(b,i%M) for i in range(N)] for b in range(M)]
    # Scale each column by the known boundary D factors before rank testing.
    for word in range(N):
        letters = [(word >> (W*i))%M for i in range(L)]
        x = h[letters[-1]::M]
        for b in reversed(letters):
            x = vertical([a*y for a,y in zip(contact[b],x)],t,n)
        yield [y/x[0] for y in x]


def elimination(A):
    pivots = []
    for i in range(len(A)):
        j = max(range(i,len(A)),key=lambda j:abs(A[j][i]))
        A[i], A[j] = A[j], A[i]
        p = A[i][i]
        assert p
        pivots.append(abs(p))
        for j in range(i+1,len(A)):
            c = A[j][i]/p
            for r in range(i+1,len(A)):
                A[j][r] -= c*A[i][r]
    return pivots


def check(case):
    W,L,t = case["W"],case["L"],D(str(case["t"]))
    with localcontext() as ctx:
        runs = []
        for prec in [70,100]:
            ctx.prec = prec
            h, it, e = principal(t,W,L)
            piv = elimination(list(columns(t,W,L,h)))
            runs.append(dict(precision=prec, iterations=it, pf_change=str(e),
                             rank=len(piv), abs_det=format(prod(piv),".12E"), min_pivot=format(min(piv),".12E")))
        assert runs[0]["abs_det"] == runs[1]["abs_det"]
    return dict(W=W,L=L,t=str(t),rank64=case["rank"],runs=runs)


if __name__ == "__main__":
    data = Path(__file__).with_name("Bridge155Check.json")
    results = []
    for c in json.loads(data.read_text(encoding="utf8"))["principal"]:
        if c["rank"] < c["dimension"]:
            r = check(c)
            results.append(r)
            print(r,flush=True)
    Path(__file__).with_suffix(".json").write_text(json.dumps(results,indent=2)+"\n",encoding="utf8")
