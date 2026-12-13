"""First omitted term for the L1 truncated past, counted by pairs of geodesics."""
import json
from functools import lru_cache
from itertools import product
from pathlib import Path
from collections import defaultdict
root=Path(__file__).resolve().parent

def count(N):
    # At each step sign of any nonzero coordinate is fixed forever.
    # The final filter on the common endpoint eliminates duplicate orthants.
    total=[0]*(N+1)
    origin=(0,0,0)
    for s in product((-1,1),repeat=3):
        @lru_cache(None)
        def forward(v):
            out=[]
            for j in range(3):
                u=tuple(x+(i==j)*s[j] for i,x in enumerate(v))
                if u<origin:
                    out.append(u)
            return out
        state={(origin,origin):1}
        for n in range(1,N+1):
            nxt=defaultdict(int)
            for (a,b),w in state.items():
                for u in forward(a):
                    for v in forward(b):
                        if u==v:
                            if n>=2 and all(u[j] or s[j]<0 for j in range(3)):
                                total[n]+=w
                        elif n<N:
                            nxt[(u,v) if u<v else (v,u)] += w
            state=nxt
    assert all(x%2==0 for x in total)
    return [x//2 for x in total]

if __name__=='__main__':
    counts=count(12)
    print('N',counts)
    runs=json.loads((root/'Corner180.json').read_text())['rows']
    for j,r in enumerate(runs):
        R=r['radius']
        predicted=r['h_even_from_8'][R+1]-16*counts[R+1]
        if j+1<len(runs):
            assert predicted==runs[j+1]['h_even_from_8'][R+1]
        r['first_corrected']=predicted
        print(R,predicted)
    (root/'Paths180.json').write_text(json.dumps(dict(
        pairs_by_distance=counts, corrected=[r['first_corrected'] for r in runs]),
        indent=2)+'\n')
