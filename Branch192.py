"""The first missing term in the degree (m-j)=4 part of the axis expansion.
No input from the spin recursion enters 'at_four'. Exact arithmetic only."""
from Cavity192 import choose,axis,loop,root,lift,series
from Gas192 import density,fit
from math import factorial
from functools import cache
import sys,json

def join(j,k,q):
    # Two squares, sharing a bond (q=3), sharing a vertex (q=4),
    # or with a path of q-4 fresh directions between them.
    M=k-j-3;N=k+q+2;T=q+3
    p=sum(c*choose(N,M-i) for i,c in enumerate((T,6*T+4,12*T+12,8*T+8)))
    mult=(12 if q==3 else 2**(q-3)*factorial(q))
    return (-1)**(k+j+1)*mult*choose(j,q)*(2*k)**(j-q)*p

def at_four(j,k):
    m=j+4
    small=axis(j,k,m)
    rect=sum((-1)**(j-n)*choose(j,n)*2*choose(n,2)*loop(n,k,m,6) for n in range(j+1))
    octag=sum((-1)**(j-n)*choose(j,n)*648*choose(n,4)*loop(n,k,m,8) for n in range(j+1))
    return (*small,rect,octag,*(join(j,k,q) for q in range(3,j+1)))

def direct(n,m):
    return fit([density((0,)*n,m,set(),{},a)[m] for a in range(2*m+2)])

def check():
    if not __debug__:raise RuntimeError('assertions required')
    fld=json.loads((root/'Field192.json').read_bytes())['axis_rows']
    rows=[]
    for j in (1,2,3):
        m=j+4
        obs=[0]*(2*m+2)
        for n in range(1,j+1):
            for i,v in enumerate(direct(n,m)):obs[i]+=(-1)**(j-n)*choose(j,n)*v
        from Gas192 import occupancy
        for k in range(1,81):
            row=at_four(j,k)
            assert sum(row)==occupancy(obs,k),(j,k,row,occupancy(obs,k))
            if k<=7:
                assert sum(row)==lift(fld[k-1][j],m)
        rows.append(dict(j=j,m=m,density=obs))
        print('direct density crosscheck',j,obs,flush=True)
    parts={k:at_four(3,k) for k in range(6,12)}
    assert parts[6]==(0,0,0,0,0,72)
    assert parts[7][3:]==(504,0,-1344)
    print('m=7 component rows',parts)
    return dict(direct=rows,breakdown=parts)

if __name__=='__main__':
    r=check()
    out=root/'Branch192.json'
    blob=(json.dumps(r,indent=2)+'\n').encode()
    if sys.argv[1:]==['--init'] and not out.exists():out.write_bytes(blob)
    if out.read_bytes()!=blob:raise ValueError('branch check changed')
