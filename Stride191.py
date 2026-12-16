"""A five-step certificate, constructed from integer path counts.
The kernel checks all 7776 rows independently of this generator.
"""
from pathlib import Path
import sys,json
from hashlib import sha256

N=6**5
def allowed(i,d):
    v=[0,0,0]
    for k in range(6):
        v[d%3]+=1 if d<3 else -1
        if k%2 and not any(v):return False
        d=i%6
        i//=6
    return True

def make():
    outgoing=[[(1090 if d<3 else 981,(6*i+d)%N) for d in range(6) if allowed(i,d)]
              for i in range(N)]
    def step(h):return [sum(c*h[j] for c,j in row) for row in outgoing]
    h=[1]*N
    for _ in range(12):h=step(h)
    z=max(h)
    a=[(1022*v+z//2)//z for v in h]
    y=step(a)
    print('min/max',min(a),max(a),'worst slack',min(4990*b-c for b,c in zip(a,y)))
    assert 512<=min(a)<=max(a)<1024 and all(c<=4990*b for b,c in zip(a,y))
    u=sum(x<<(10*i) for i,x in enumerate(a))
    return '0x'+format(u,'x')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    line='def packed : ℕ := '+make()
    path=Path(__file__).with_suffix('.lean')
    src=path.read_text('utf8')
    marker='-- GENERATED_WEIGHT_VECTOR'
    if sys.argv[1:]==['--init'] and marker in src:
        src=src.replace(marker,line)
        path.write_text(src,encoding='utf8',newline='\n')
    assert line in src.splitlines()
    print('hex certificate verified',sha256(line.encode()).hexdigest())
