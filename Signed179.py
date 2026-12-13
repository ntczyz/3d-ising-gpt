"""Formal high-temperature candidate fixed by the necessary inverse-moment rate.
Only arithmetic on a previous scalar series is done here, not a lattice proof.
No float and no Ising parameters fitted from distance data.
"""
import ast
from fractions import Fraction as F
import json
from pathlib import Path

root = Path(__file__).resolve().parent
known = ["0","0","3","22","375/2","1980","24044",
         "319170","18059031/4","201010408/3","5162283633/5","16397040750",
         "266958797382","4437596650548","525549581866326/7","6448284363491202/5"]
reference = root / 'IsotropicPlane136.py'
if reference.is_file():
    source = reference.read_text(encoding='utf8')
    assert known == ast.literal_eval(source.split('true = list(map(Fraction, ')[1].split('))')[0])
phi = list(map(F, known))
D = 2*(len(phi)-1)+8

def zero():
    return [0]*(D+1)

def one():
    return [1]+[0]*D

def times(a, b):
    c = zero()
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:D+1-i]):
                if y:
                    c[i+j] += x*y
    return c

def plus(a,b):
    return [x+y for x,y in zip(a,b)]

def shift(a, n):
    return [0]*n+a[:D+1-n]

def scale(a, c):
    return [c*x for x in a]

def power(a, n):
    u = one()
    for _ in range(n):
        u = times(u,a)
    return u

def compose(f, a):
    assert not a[0]
    out = zero()
    for c in reversed(f):
        out = times(out,a)
        out[0] += c
    return out

def integer(x):
    assert F(x).denominator == 1
    return int(x)

# coefficient recursion for exp(-2 Phi) in t^2
e = [F(1)]
for n in range(1,len(phi)):
    e.append(sum(-2*k*phi[k]*e[n-k] for k in range(1,n+1))/n)
E = zero()
for n,c in enumerate(e):
    E[2*n] = integer(c)
q = plus(one(),shift(scale(one(),-1),2))
w = shift(times(power(q,2),E),1)
rhs = power(w,8)
# W has leading coefficient 1. Update h through one new coefficient at a time.
h = zero()
for n in range(8,D+1):
    delta = rhs[n]-compose(w,h)[n]
    h[n] = integer(delta)
assert compose(w,h) == rhs

# A signed chain of length n has tanh of its effective coupling +/- t^n.
# Parallel composition is (a+b)/(1+a*b). Track its numerator/denominator.
def prod(a,b):
    p,q = a
    r,s = b
    return (plus(times(p,s),times(q,r)),plus(times(q,s),times(p,r)))

def repeat(n,k):
    f = (shift(scale(one(),1 if k>0 else -1),n),one())
    out=(zero(),one())
    k=abs(k)
    while k:
        if k%2:
            out=prod(out,f)
        k//=2
        if k:
            f=prod(f,f)
    return out

p,q = zero(),one()
rows = []
for n in range(8,D+1):
    k = integer(times(h,q)[n]-p[n])
    p,q = prod((p,q),repeat(n,k))
    assert q[0]==1 and p[:n+1] == times(h,q)[:n+1]
    if n%2 == 0:
        rows.append(dict(degree=n, h=h[n],signed_paths=k))
assert p == times(h,q)
# Cross-check first departure of the parallel-path numbers from Taylor coefficients.
assert [(r['h'],r['signed_paths']) for r in rows[:5]] == [
    (1,1),(-16,-16),(72,72),(-144,-144),(-156,-156)]
record=dict(input='IsotropicPlane136.py: scalar reference coefficients, not an independent lattice calculation',
            reduced_pressure_in_t_squared=known,
            exponent=8,through_degree=D, equation='W(h) = W(t)^8; W=t*(1-t^2)^2*exp(-2Phi)',
            equation_residual_through_D=0,parallel_residual_through_D=0,rows=rows)
(root/'Signed179.json').write_text(json.dumps(record,indent=2)+'\n', encoding='utf8')
for r in rows:
    print(r['degree'],r['h'],r['signed_paths'])
