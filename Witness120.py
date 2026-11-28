from pathlib import Path
from PlaneRenewal120 import Q,enclose

def witness(h,w):
    n=1<<(h*w)
    edges=[(i*w+j,i*w+j+1) for i in range(h) for j in range(w-1)]
    edges += [(i*w+j,(i+1)*w+j) for i in range(h-1) for j in range(w)]
    d=[sum(((x>>i)^(x>>j))&1 for i,j in edges) for x in range(n)]
    H=[39**e*61**(len(edges)-e) for e in d]
    a=[10**44]*n
    for _ in range(55):
        u=[z*t for z,t in zip(a,H)]
        for i in range(h*w): u=[61*z+39*u[x^(1<<i)] for x,z in enumerate(u)]
        m=max(u); a=[z*10**44//m for z in u]
    return a

s='import Lean\nnamespace Witness120\n'
for h,w,name in [(2,3,'small'),(3,3,'square')]:
    a=witness(h,w)
    s+='def '+name+' : Array Nat := #['+', '.join(map(str,a))+']\n'
Path('Witness120.lean').write_text(s+'end Witness120\n',encoding='utf8')
