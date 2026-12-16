"""Exact change of high-temperature coordinates.
Compare the chain-rule triangle against a direct binomial series division.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent

def change(u,N):
    a=[[Q(int(i==j==0)) for j in range(N+2)] for i in range(N+1)]
    for i in range(N):
        for j in range(1,i+2):
            a[i+1][j]=((i-1)*a[i-1][j]+j*u*(a[i][j-1]-a[i][j+1]))/(i+1)
    b=[Q(1)]
    for i in range(N):b.append(b[-1]*(u-i)/(i+1))
    f=[Q(0)]
    for i in range(1,N+1):
        f.append((b[i] if i%2 else 0)-sum(b[k]*f[i-k] for k in range(2,i+1,2)))
    def mul(v,w):
        return [sum(v[j]*w[i-j] for j in range(i+1)) for i in range(N+1)]
    p=[Q(1)]+[Q(0)]*N
    for j in range(N+1):
        assert p==[a[i][j] for i in range(N+1)]
        p=mul(p,f)
    return a

def build():
    if not __debug__:raise RuntimeError('assertions required')
    rows=json.loads((root/'CompactLong190.json').read_bytes())['rows']
    result={}
    for u in [Q(1),Q(1,2),Q(1,10**8)]:
        w=change(u,15);data=[]
        for k in range(8):
            v=[sum(w[2*k+1][2*j+1]*rows[j]['values'][i] for j in range(k+1)) for i in range(8)]
            c=[sum(w[2*k+1][2*j+1]*rows[j]['newton'][h] for j in range(h,k+1))
               for h in range(k+1)]
            assert all(v[i]==sum(comb(i,h)*t for h,t in enumerate(c)) for i in range(8))
            assert v[2]==sum(comb(2,j)*s for j,s in enumerate(c[:3]))
            if u==1:assert v==rows[k]['values']
            data.append({'degree':2*k+1,'n=3':str(v[2]),'newton':[str(g) for g in c]})
        result[str(u)]=data
    return result

if __name__=='__main__':
    data=build()
    path=root/'Change191.json'
    out=(json.dumps(data,indent=2)+'\n').encode()
    if sys.argv[1:]==['--init'] and not path.exists():path.write_bytes(out)
    if out!=path.read_bytes():raise ValueError('source changed')
    print('three exact substitutions, 768 triangle entries, 192 dimension nodes')
    print([r['n=3'] for r in data['1/100000000'][:3]])
