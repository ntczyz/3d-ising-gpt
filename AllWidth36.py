"""Exact all-width certificate for the quartic feedback. Input is Jet36's symbolic edge templates."""
from collections import Counter
from time import perf_counter
from Family36 import families36
from LocalFeedback35 import build,colour
import json
from pathlib import Path

def polyprod(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,u in enumerate(b): out[i+j]+=v*u
    return out

def rounded_digits(a,shift):
    base=1<<shift
    vals=[]
    while a:
        d=(a+base//2)%base-base//2
        vals.append(d)
        a=(a-d)//base
    return vals

def moments(limit=58,shift=640):
    # y=2^shift; x=y². Each column contributes y^0,y^1 or y^2.
    results=[0]*(limit+1)
    count=maxrow=maxheight=0
    possible=set()
    tic=perf_counter()
    for ix,(factor,offset,a,b) in enumerate(families36()):
        T,target,states=build(a,b,True)
        height=lambda state: sum(col[0][1]+sum(2*used-cut.bit_count() for cut,used,delta in col[1:]) for col in state)
        ht=[height(s) for s in states]
        maxheight=max(maxheight,max(ht))
        M=max(sum(abs(v) for _,_,v in row) for row in T)
        maxrow=max(maxrow,M)
        count+=len(T)
        # Certify that the equal-height diagonal action agrees row-by-row
        # with the universal signed zero-excess double-matching cut matrix.
        from LocalFeedback35 import local
        for i,row in enumerate(T):
            assert all(ht[i]<=ht[j] for j,h,v in row)
            state=states[i]
            stay=Counter()
            for j,h,v in row:
                if ht[i]==ht[j]:
                    dest=states[j]
                    assert all(p[0][1]==q[0][1] and p[1:]==q[1:] for p,q in zip(state,dest))
                    stay[dest[0][0][0],dest[1][0][0],h]+=v
            cutA,cutB=state[0][0][0],state[1][0][0]
            # An unfinished sparse stub strictly raises height when it is consumed.
            # If all sparse cuts vanish, future budget tests are independent of dense cuts.
            inactive=any(k for col in state for k,used,delta in col[1:])
            if inactive: assert not stay
            else:
                expected=Counter()
                for ca,ma,ea,na in local(cutA):
                    for cb,mb,eb,nb in local(cutB):
                        if ea==eb==0 and ma==mb:
                            expected[ca,cb,ma.bit_count()]+=(-1)**(na+nb)
                assert +stay==+expected and +(-stay)==+(-expected)
            possible.add((cutA,cutB))
        # For large widths use forward sparse operator; add the tier shifts only once per destination.
        by_dest=[[] for _ in T]
        for i,row in enumerate(T):
            for j,h,c in row: by_dest[j].append((i,h,c))
        ops=[]
        for row in by_dest:
            ops.append([[(i,c) for i,h,c in row if h==k] for k in (0,1,2)])
        vec=[0]*len(T);vec[0]=1
        for w in range(limit+1):
            if target is not None: results[w]+=factor*(vec[target]<<((2-offset)*shift))
            if w==limit:break
            nv=[]
            for groups in ops:
                val=0
                for group in reversed(groups):
                    val<<=shift
                    for i,c in group:
                        if c==1:val+=vec[i]
                        elif c==-1:val-=vec[i]
                        else:val+=c*vec[i]
                nv.append(val)
            vec=nv
        if (ix+1)%30==0: print(ix+1,count,round(perf_counter()-tic,2),flush=True)
    assert all(n%(1<<(2*shift))==0 for n in results)
    results=[n>>(2*shift) for n in results]
    facsum=sum(abs(c) for c,*_ in families36())
    # each coefficient of F_W bounded by the sum of absolute path counts
    assert facsum*maxrow**limit < (1<<(shift-1)), (facsum,maxrow)
    rows=[]
    for n in results:
        digits=rounded_digits(n,shift)
        assert all(a==0 for a in digits[1::2])
        rows.append(digits[::2])
    return rows,dict(states=count,blocks=len(families36()),max_row_norm=maxrow,height=maxheight,limit=limit,shift=shift)

if __name__=='__main__':
    import sys
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 58
    shift=int(sys.argv[2]) if len(sys.argv)>2 else 768
    rows,cert=moments(limit,shift)
    print(cert,flush=True)
    Path(__file__).with_name('Family36Coefficients.json').write_text(json.dumps(dict(certificate=cert,rows=rows)),encoding='utf8')
