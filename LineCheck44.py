"""Compare a direct complete Boolean-lattice eigenvector recursion to the analytic quotient."""
from fractions import Fraction as F

def check(r,m):
    h=r*r
    a=[F(1)]
    for s in range(1,1<<m):
        d=r**(4*s.bit_count()-2*(s&(s>>1)).bit_count())
        vals=F(0);j=s
        while j:
            j=(j-1)&s
            vals+=a[j]
        a.append(d*vals/(1-d))
    B=[F(1)]
    for j in range(1,m+2):B.append(-B[-1]*(1-h)*h**j/(1-h**j)**2)
    line=[]
    for j in range(m+1):
        A=B[j+1]*(1-h**(-j-1))
        line.append(A-sum(B[k]*line[j-k] for k in range(1,j+1)))
        assert line[-1]==a[(1<<j)-1]
    for s,amp in enumerate(a):
        runs=bin(s)[2:].split('0')
        prod=F(1)
        for run in runs:prod*=line[len(run)]
        assert amp==prod
    print(r,'all',len(a),'support masks verified; straight length',m,float(line[-1]))
if __name__=='__main__':
    check(F(25,39),10)
    check(F(1,3),10)
