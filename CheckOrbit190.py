"""Check the dimension-polynomial construction against independent results."""
from pathlib import Path
import sys
import json
from fractions import Fraction
from math import factorial,comb
from Orbit190 import project

def save(name,x):
    f=Path(name+'190.json')
    b=(json.dumps(x,sort_keys=True,indent=1)+'\n').encode()
    if f.exists() and f.read_bytes()!=b:raise ValueError(f.name+' has changed')
    f.write_bytes(b)

def cubic():
    a=json.loads(Path('AxisFold135.json').read_bytes())
    n,d=a['numerator'],a['denominator']
    z=[Fraction(0)]
    u=[1]
    for i in range(1,12):
        z.append(Fraction(n[i]-sum(d[j]*z[i-j] for j in range(1,i+1)),d[0]))
        if i>1:u.append(2*(i*z[i]-(i-1)*z[i-1])/3)
    assert all(int(x)==x for x in u)
    return list(map(int,u))
def chord(k):
    c=[0,1]
    for j in range(2,k+2):
        c.append((j-1)*sum(c[i]*c[j-i] for i in range(1,j)))
    return c[-1]*(2**k)*factorial(k)

def plane(K):
    # Onsager energy, with complete elliptic K expressed by central binomial squares.
    # c = coth(2k)[1 + (2 tanh^2(2k)-1) * (2/pi) K(2 sinh(2k)/cosh^2(2k))]/2.
    # (2/pi) K(h) = sum C(2j,j)^2/16^j * h^(2j).
    # h=4t*(1-t^2)/(1+t^2)^2, 2 tanh^2(2k)=8t^2/(1+t^2)^2.
    r=(K+1)//2
    def power(n,i):
        if i<0:return 0
        return comb(n,i) if n>=0 else (-1)**i*comb(-n-1+i,i)
    g=[]
    for i in range(r+1):
        g.append(sum(comb(2*j,j)**2*sum((-1)**a*power(2*j,a)*power(-4*j,i-j-a)
                   for a in range(i-j+1)) for j in range(i+1)))
    h=[int(i==0)-g[i]+8*sum(g[j]*power(-2,i-1-j) for j in range(i)) for i in range(r+1)]
    assert h[0]==0
    assert all((h[i]+h[i-1])%4==0 for i in range(1,r+1))
    return [(h[i]+h[i-1])//4 for i in range(1,r+1)]

def test(K):
    rows=project(K,verbose=True)
    values=cubic()
    assert values[:8]==json.loads(Path('SlabLong189.json').read_bytes())['uniform']
    small=plane(K)
    for k,r in enumerate(rows):
        assert r['newton'][-1]==chord(k)
        assert r['values'][0]==int(k==0)
        assert r['values'][1]==small[k]
        assert r['values'][2]==values[k]
        for n,w in enumerate(r['values'],1):
            assert w==sum(comb(n-1,j)*z for j,z in enumerate(r['newton']))
    save('Orbit' if K==13 else 'OrbitLong',dict(rows=rows,
        independent_2d=small,independent_3d=values[:len(rows)]))
if __name__=='__main__':
    test(15 if '--long' in sys.argv else 13)
