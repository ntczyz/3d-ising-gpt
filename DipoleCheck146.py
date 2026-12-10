"""Integer spectral moments from two distinguishable walkers on an actual transverse square."""
from collections import Counter
from math import comb
from pathlib import Path
import json

D=((1,0),(-1,0),(0,1),(0,-1))

def pair_count(n):
    states={(0,0,1,0):1}
    moments=[]
    for i in range(n+1):
        moments.append(sum(v for (x,y,X,Y),v in states.items() if X-x==1 and Y==y))
        if i<n:
            nxt=Counter()
            for (x,y,X,Y),v in states.items():
                for a,b in D:
                    if (x+a,y+b)!=(X,Y): nxt[x+a,y+b,X,Y]+=v
                    if (X+a,Y+b)!=(x,y): nxt[x,y,X+a,Y+b]+=v
            states=nxt
    return moments

def relative_count(n):
    states={(1,0):1}
    moments=[]
    for _ in range(n+1):
        moments.append(states.get((1,0),0))
        nxt=Counter()
        for (x,y),v in states.items():
            for a,b in D:
                if (x+a,y+b)!=(0,0): nxt[x+a,y+b]+=2*v
        states=nxt
    return moments

def green(n):
    g=[2**j*comb(j,j//2)**2 if j%2==0 else 0 for j in range(n+3)]
    inv=[1]
    for j in range(1,n+3):
        inv.append(-sum(g[k]*inv[j-k] for k in range(1,j+1)))
    return [g[j]-(g[j+2]+inv[j+2])//64 for j in range(n+1)]

if __name__=='__main__':
    a=pair_count(12)
    b=relative_count(24)
    c=green(24)
    assert a==b[:13] and b==c
    data=dict(full_pairs=a,relative=b,green=c)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print(a)
    print(b[::2])
