"""Factor-degree sieve for the physical 3x4 Perron root at tanh K=5/23."""
from flint import nmod_poly
from sympy import primerange
from Spectrum77 import free_sequence, orbits


def berlekamp_massey(seq,p):
    C,B=[1],[1]
    L,age,old=0,1,1
    for n,s in enumerate(seq):
        delta=(s+sum(C[j]*seq[n-j] for j in range(1,L+1)))%p
        if not delta:
            age+=1
            continue
        prev=C.copy()
        coeff=delta*pow(old,-1,p)%p
        C += [0]*max(0,len(B)+age-len(C))
        for j,b in enumerate(B):
            C[j+age]=(C[j+age]-coeff*b)%p
        if 2*L<=n:
            L,B,old,age=n+1-L,prev,delta,1
        else: age+=1
    return C[:L+1][::-1]


def sieve():
    os=orbits(3,4)
    n=len(os)
    possible=set(range(n+1))
    for p in primerange(1009,2000):
        seq=free_sequence(3,4,int(p),os)
        poly=nmod_poly(berlekamp_massey(seq,int(p)),int(p))
        if poly.degree()!=n: continue
        _,factors=poly.factor()
        degrees=sorted(f.degree() for f,e in factors for _ in range(e))
        subset={0}
        for d in degrees: subset|={i+d for i in subset}
        if not possible<=subset:
            possible &= subset
            print(p,degrees,"possible",len(possible), sorted(possible) if len(possible)<25 else "",flush=True)
        if len(possible)==2: break
    return possible


if __name__=="__main__":
    print(sieve())
