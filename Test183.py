"""Exact tests for the first-return formula and leading shell pivots. Stdlib only."""
from collections import defaultdict, Counter
from itertools import product, combinations
from math import comb
from pathlib import Path
import json

root = Path(__file__).resolve().parent
zero = (0,0,0)
states = [zero] + [v for v in product((-1,0,1), repeat=3) if v < zero]
assert len(states)==14

def first(N):
    # Compute B via the same endpoint in two copies, then solve B y = 1.
    # y refers to the constant vector of ones, not the first row of B^{-1}.
    B = [[Counter() for _ in states] for n in range(N+1)]
    moves = [[] for _ in states]
    for i,v in enumerate(states):
        for k in range(3):
            for step in ((v[k],) if v[k] else (-1,1)):
                w = v[:k] + (step,) + v[k+1:]
                if w < zero:
                    moves[i].append((states.index(w), k==0, k==1))
    for i in range(14):
        D = {(i,0,0):1}
        for n in range(N+1):
            E = defaultdict(int)
            for (j,x,y),a in D.items():
                B[n][i][j] += a*a
                if n<N:
                    for t,dx,dy in moves[j]:
                        E[t,x+dx,y+dy] += a
            D = E
    Y = [[1]*14]
    for n in range(1,N+1):
        Y.append([-sum(w*Y[n-k][j] for k in range(1,n+1)
                     for j,w in B[k][i].items()) for i in range(14)])
    assert Y[1][0]==-3 and all(row[0]%2==0 for row in Y[2:])
    return [0,0]+[-row[0]//2 for row in Y[2:]]

def test_paths(n):
    A=[sum(comb(i,k)**2*comb(2*k,k) for k in range(i+1)) for i in range(n+1)]
    F=[0]
    for i in range(1,n+1):
        F.append(A[i]-sum(F[k]*A[i-k] for k in range(1,i)))
        assert 9**i <= 3*i*A[i] and (i+1)*A[i] <= 9**i
        if i>=2:
            assert i*i*A[i]==(10*i*i-10*i+3)*A[i-1]-9*(i-1)**2*A[i-2]
    N = first(n)
    for i in range(2,n+1):
        assert 0 < F[i] <= 2*N[i] and N[i] <= 4*F[i]
    assert N[2:13]==[3,19,125,857,6097,44751,336957,2590177,20248145,160482791,1286587843]
    for fn,key in [('Renew180.json','counts'),('Paths180.json','pairs_by_distance')]:
        if (root/fn).exists():
            ref=json.loads((root/fn).read_text(encoding='utf8'))[key]
            assert N[:len(ref)]==ref
            print('matched',fn,'through',len(ref)-1)
    if (root/'Check182.json').exists():
        check=json.loads((root/'Check182.json').read_text(encoding='utf8'))['checks']
        assert all(N[e['m']]==e['gain'][0] for e in check)
        print('matched Check182.json through',check[-1]['m'])
    return dict(ordered_meet=A,ordered_first=F,physical_unordered=N)

def shell(m):
    return [p for p in product(range(-m,m+1),repeat=3) if p<zero and sum(map(abs,p))==m]

def pivots(m):
    V=shell(m)
    n=len(V)
    assert n==2*m*m+1
    W=set(shell(m+1))
    shift={(x-1,y,z):i for i,(x,y,z) in enumerate(V)}
    assert W.issuperset(shift)
    step=[]
    for i,x in enumerate(V):
        neigh=[w for w in W if sum(abs(a-b) for a,b in zip(x,w))==1]
        step.append([shift[w] for w in neigh if w in shift])
        assert i in step[-1] and all(j==i or x[0]<V[j][0] for j in step[-1])
    # In a leading row, each inner source selects exactly one outgoing edge.
    # Any parity outside the chosen columns or a repeated endpoint lowers
    # the projected size or vanishes. Test the entire equal-size block.
    rows=0
    off=0
    for s in (range(2,n+1,2) if m<=2 else (2,)):
        for S in combinations(range(n),s):
            coeff=Counter(tuple(sorted(w)) for w in product(*(step[i] for i in S))
                          if len(set(w))==s)
            assert coeff.pop(S)==1
            assert all(sum(V[i][0] for i in S)<sum(V[j][0] for j in U) for U in coeff)
            off+=len(coeff)
            rows+=1
    assert rows==(2**(n-1)-1 if m<=2 else comb(n,2))
    return dict(j=m,n=n,all_sizes=(m<=2),rows=rows,off_diagonal=off,
                channels=[sum(comb(n,2*k) for k in range(1,min(r+1,n//2)+1)) for r in range(3)])

if __name__=='__main__':
    assert __debug__, 'do not use -O'
    d=test_paths(60)
    print('N60',d['physical_unordered'][-1])
    d['pivots']=[pivots(m) for m in range(1,11)]
    print('rows',sum(p['rows'] for p in d['pivots']))
    (root/'Test183.json').write_text(json.dumps(d,indent=2)+'\n',encoding='utf8')

