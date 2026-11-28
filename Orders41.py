from itertools import permutations
from Six41 import S,pairs,fours,comp,sign,pf,state
import numpy as np
def scan(p,q):
    v=state(p,q,2)
    pos=[]
    ferro=[]
    for tail in permutations([1,2,5,4,3]):
        if tail[0]>tail[-1]: continue
        order=(0,)+tail
        m=lambda s: v[sum(1<<order[i] for i in s)]/v[0]
        A={s:m(s) for s in pairs}
        C={s:m(s)-pf(A,s) for s in fours}
        P={s:sign(s,comp(s))*C[comp(s)] for s in pairs}
        H=pf(P,S)
        R=m(S)-pf(A,S)-sum(A[s]*P[s] for s in pairs)
        if H<=0: continue
        adj={s:sign(s,comp(s))*pf(P,comp(s)) for s in pairs}
        roots=np.roots([H,-R,-1])
        minprob=1
        minimum=1
        for u in roots:
            B={s:A[s]+u*adj[s] for s in pairs}
            minimum=min(minimum,min(B.values()),min(min(B[i,j]*B[k,l],B[i,l]*B[j,k])-B[i,k]*B[j,l] for i,j,k,l in fours))
            sp={s:pf(B,s) for s in [(),*pairs,*fours,S]}
            minprob=min(minprob,min(sum((-1)**sum(mask>>i&1 for i in s)*g for s,g in sp.items()) for mask in range(32))/64)
        if minimum>=-1e-14: ferro.append(order)
        if minprob>0: pos.append((minprob,order))
    print('GKS-compatible',ferro)
    print(p,q,len(pos),sorted(pos,reverse=True)[:3])
if __name__=='__main__':
    scan(7,32)
    scan(1,2)
