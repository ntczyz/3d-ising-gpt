"""Compare two all-orders formulas with the reduced pressure table.
Data: H. Arisue and T. Fujiwara, hep-lat/0209002, Table I.
The table covers z^2 through z^46. Its tests do not prove identities.
Run from any directory. No writes and no extra dependencies.
"""
from fractions import Fraction
from math import comb
import json
from pathlib import Path
terms = list(map(Fraction,["0","3","22","375/2","1980","24044","319170","18059031/4","201010408/3","5162283633/5","16397040750","266958797382","4437596650548","525549581866326/7","6448284363491202/5","179577198475709847/8","395251648062268272","21093662188820520521/3","126225408651399082182","4569217533196761997785/2","291591287110968623857940/7","8410722262379235048686604/11","14120314204713719766888210"]))
N = len(terms)
H = [0]+[int(2*i*f) for i,f in enumerate(terms,1)]
assert all(H[i] == 2*i*f for i,f in enumerate(terms,1))
C = [int(i==0)+(H[i+1]-H[i])//3 for i in range(N)]
assert all((H[i+1]-H[i])%3 == 0 for i in range(N))
W=[comb(2*i,i)*sum(comb(i,k)**2*comb(2*k,k) for k in range(i+1)) for i in range(1,N+1)]
b=[1]
for n in range(1,N+1):
    b.append(-sum(W[i-1]*b[n-i] for i in range(1,n+1)))
    assert b[-1]%6 == 0

def bin(k,n):
    return 0 if n<0 else (-1)**n*comb(n+k-1,k-1)

def A(i):
    if i <= 0: return 0
    return (comb(2*i+1,5)+(A(i//2) if i%2==0 else 0))%2
def back(i):
    return -8*(A(i+1)+A(i)+sum(bin(3,i-j) for j in (1,2,3)))
def walk(i):
    return -sum(b[k+1]//6*bin(2*k+1,i-k) for k in range(i+1))
def base(i):
    return -4*((i%2)+bin(2,i-2))
def total(i):
    return walk(i)+base(i)+back(i)
def lac(k,i):
    e=k
    while e <= i:
        yield comb(i-1,e-1)
        e*=2
def closed(i):
    return sum(lac(2,i))+sum(lac(3,i))+2*(sum(lac(7,i))+(comb(i,2) if i else 0))

def check_all():
    old = json.loads((Path(__file__).resolve().parents[1]/"CompactLong190.json").read_text("utf8"))
    assert C[:8] == old['independent_3d']
    assert all(H[i]%4==0 for i in range(N+1))
    assert all((H[i]//4-closed(i))%4 == 0 for i in range(1,N+1))
    assert all((C[i]-total(i))%16 == 0 for i in range(N))
    print("C3 mod 16 agrees through degree",2*N-1)
    print("zH/4 mod 4 agrees through degree",2*N)
    def missing(i):
        return -8*bin(7,i-7)
    def shallow(i):
        return -8*sum(bin(15,i-j) for j in (5,9,15))
    for trial in [missing,shallow,back]:
        bad = [2*i+1 for i in range(N) if (C[i]-walk(i)-base(i)-trial(i))%16]
        print(trial.__name__,bad)
    # Test the Green-function reduction against the lacunary formula
    # much farther than the available physical coefficients.
    for n in range(N+1,257):
        W.append(comb(2*n,n)*sum(comb(n,k)**2*comb(2*k,k) for k in range(n+1))%96)
        b.append(-sum(W[i-1]*b[n-i] for i in range(1,n+1))%96)
        assert b[-1]%6 == 0
        assert (3*total(n-1)-4*(closed(n)-closed(n-1)))%16 == 0
    print("Post-reduction identity agrees to degree 512, without lattice input above 46")

if __name__ == "__main__":
    check_all()
