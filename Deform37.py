from pathlib import Path
from collections import Counter
import json,re
import sympy as s
x,z=s.symbols('x z')
U=1-x*z
D=1-(1+2*x)*z-(x+2*x**2)*z*z+x**3*z**3
n1=2*x*z+4*x*(2*x+5)*z**2-2*x*(2*x**2+4*x-1)*z**3-4*x**3*z**4
n2=0
for i,line in enumerate(Path('Numerator36.lean').read_text().splitlines()[2:-2]):
    n2+=sum(int(c)*x**j for j,c in enumerate(re.findall('-?\d+',line)))*z**i
R=json.loads(Path('ExactRows37.json').read_text())['rows']
Q=s.Poly(D**4*U**3,z)
pol=Counter()
for w in range(18):
    for (i,),p in Q.terms():
        if i<=w:
            for j,v in enumerate(R[w-i]):
                pol[w]+=p*v*x**j
n3=sum(s.expand(p)*z**i for i,p in pol.items())
for order,n,div in [(2,n2-n1**2,D),(3,n3-U*(2*n1*n2-n1**3),D**2)]:
    q,r=s.div(s.Poly(n,x,z),s.Poly(div,x,z))
    print('order',order,'rem',s.factor(r.as_expr()),'quot degree',q.total_degree())
field=s.QQ.frac_field(x)
def P(v):return s.Poly(v,z,domain=field)
L=P(D); J=P(U);inv=J.invert(L)
h=8/(1+x)
c3=32/x
c2=-8*(17*x+7)/(x*(1+x))
c1=8*(42*x*x+16*x+3)/(x*(1+x)**2)
ns=[J,P(n1),(P(n2)-P(h)*L**3).exquo(J),(P(n3)-L**4*(P(c3)+P(c2)*J+P(c1)*J**2)).exquo(J**3)]
a=[];b=[]
for i in range(1,4):
    raw=ns[i]
    for j in range(1,i):raw+=a[j-1]*ns[i-j]*L**(j-1)
    main=raw.exquo(L**(i-1))
    adj=((-main*inv)%L)
    adj=adj-adj.nth(0)*L
    num=(main+adj*J).exquo(L)
    a.append(adj);b.append(num)
    print('A',i,[s.factor(adj.nth(j)) for j in range(1,4)],'P',i,[s.factor(num.nth(j)) for j in range(num.degree()+1)])

def lean_poly(poly):
    terms=s.Poly(poly,x,z).terms()
    rows=[[0]*(max(i for (i,j),_ in terms)+1) for k in range(max(j for (i,j),_ in terms)+1)]
    for (i,j),c in terms:
        assert c.is_Integer
        rows[j][i]=int(c)
    def trim(a):
        while a and a[-1]==0: a.pop()
        return a
    return '#['+',\n'.join('#['+','.join(map(str,trim(r)))+']' for r in rows)+']'

scale=x*x*(1+x)**2
rows=['namespace Old37Data']
def export(name,poly):rows.append('def '+name+' : Array (Array Int) := '+lean_poly(s.cancel(poly)))
for i,data in enumerate(ns[2:],2):export('old'+str(i),scale*data.as_expr())
for i in range(3):
    export('den'+str(i+1),scale*a[i].as_expr())
    export('num'+str(i+1),scale*b[i].as_expr())
rows.append('end Old37Data')
Path('Old37Data.lean').write_text('\n'.join(rows)+'\n',encoding='utf8')
