"""Build explicit numerator, reduced-pole certificate and the W≤10 table."""
from pathlib import Path
from collections import Counter
import json
import sympy as sp
def generate():
    data=json.loads(Path('ExactRows37.json').read_text())
    rows=data['rows']
    assert rows[:11]==json.loads(Path('Direct37Rows.json').read_text())
    x,z=sp.symbols('x z')
    D=1-(1+2*x)*z-(x+2*x*x)*z**2+x**3*z**3
    U=1-x*z;Q=D**4*U**3
    def product(q):
        terms=sp.Poly(q,z,x).terms()
        out=[]
        for n in range(len(rows)):
            a=Counter()
            for (i,j),c in terms:
                if i<=n:
                    for k,v in enumerate(rows[n-i]):a[k+j]+=int(c)*v
            out.append([a[k] for k in range(max((k for k,v in a.items() if v),default=-1)+1)])
        return out
    def expr(r):
        return sum(z**i*sum(v*x**j for j,v in enumerate(p)) for i,p in enumerate(r))
    nums=product(Q)
    assert not any(nums[18:])
    N=expr(nums)
    assert sp.expand(expr(product((D*U)**7))-N*D**3*U**4)==0
    assert sp.gcd(N,Q)==1
    # Exact partial fractions at the introduced root x.
    series=[sp.factor(((-1/x)**k/sp.factorial(k)*sp.diff(N/D**4,z,k)).subs(z,1/x)) for k in range(3)]
    print('at positive root',series)
    rem=sp.cancel((x*(1+x)**2*N-D**4*(32*(1+x)**2-8*(17*x+7)*(1+x)*U+8*(42*x*x+16*x+3)*U**2))/U**3)
    assert sp.denom(rem)==1
    def dense(expr):
        p=sp.Poly(expr,z,x)
        by=Counter(dict(p.terms()))
        return [[int(by[i,j]) for j in range(max((j for (a,j),v in by.items() if a==i and v),default=-1)+1)] for i in range(p.degree(z)+1)]
    def leandata(name,r):
        return 'def '+name+' : Array (Array Int) := #[\n'+',\n'.join(' #['+','.join(map(str,v))+']' for v in r)+'\n]\n'
    path=Path('Coefficients37.lean')
    path.write_text('namespace Coefficients37\n'+leandata('actual',rows)+leandata('numerator',nums[:18])+leandata('remainder',dense(rem))+'end Coefficients37\n',encoding='utf8')
    Path('Width1to10-37.csv').write_text('width,'+','.join(f'band_{2*j}' for j in range(11))+'\n'+'\n'.join(','.join([str(i)]+list(map(str,r))+['']*(10-i)) for i,r in enumerate(rows[:11]))+'\n',encoding='utf8')
    # independent finite-field specializations with 82 columns
    samples=json.loads(Path('Samples37.json').read_text())
    for y,sequence in zip(samples['markers'],samples['samples']):
        p=samples['prime'];a=y*y
        assert all(sum(v*a**j for j,v in enumerate(rows[w]))%p==sequence[w] for w in range(34))
        f=list(map(int,sp.Poly(Q.subs(x,a),z).all_coeffs()[::-1]))
        assert all(sum(v*sequence[w-i] for i,v in enumerate(f))%p==0 for w in range(18,len(sequence)))
if __name__=='__main__':generate()
