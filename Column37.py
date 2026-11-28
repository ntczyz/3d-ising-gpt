"""Exact weighted column automata. Compose the sparse edge insertions one at a time.
States with equal signed future signatures are merged after each insertion."""
from collections import Counter,defaultdict,deque
from functools import lru_cache
from LocalFeedback35 import local
from Jet37 import families
import numpy as np
from scipy.sparse import csr_matrix

def shrink(rows, targets):
    # All-zero future rows disappear; a distinguished zero state is included.
    flags=[int(i in targets) for i in range(len(rows))]+[0]
    rows.append([])
    classes=flags[:]
    while True:
        ids={}
        groups=[]
        signature=[]
        for i,row in enumerate(rows):
            agg=Counter()
            for m,j,v in row: agg[m,classes[j]]+=v
            sig=(classes[i],tuple(sorted((m,c,v) for (m,c),v in agg.items() if v and c!=classes[-1])))
            if sig not in ids:ids[sig]=len(ids)
            groups.append(ids[sig])
        if len(set(classes))==len(ids):
            classes=groups;break
        classes=groups
    by=classes.index
    new=[]
    for c in range(len(set(classes))):
        i=by(c); ag=Counter()
        for m,j,v in rows[i]:ag[m,classes[j]]+=v
        new.append([(m,j,v) for (m,j),v in ag.items() if v and j!=classes[-1]])
    return new,{classes[i] for i in targets},classes[0]

# Normalize the initial state to zero, remove disconnected and non-coaccessible states.
def trim(rows,fin,start):
    rev=[[] for _ in rows]
    for i,row in enumerate(rows):
        for m,j,v in row:rev[j].append(i)
    live=set(fin); q=list(fin)
    for j in q:
        for i in rev[j]:
            if i not in live: live.add(i);q.append(i)
    if start not in live:return [[]],set(),0
    visit=[start];ids={start:0};out=[]
    for i in visit:
        r=[]
        for m,j,v in rows[i]:
            if j not in live:continue
            if j not in ids:ids[j]=len(ids);visit.append(j)
            r.append((m,ids[j],v))
        out.append(r)
    return out,{ids[i] for i in fin if i in ids},0

@lru_cache(None)
def opts(cut,used,jump,h,delta,mask):
    out=[]
    for nxt,par,_,k in local(cut):
        u=used+k
        if u>h:continue
        m=mask^par; d=jump+m.bit_count()-mask.bit_count()
        if abs(delta-d)<=nxt.bit_count()+2*(h-u):
            out.append((m,(nxt,u,d)))
    return out

@lru_cache(None)
def colour(a,steps):
    if not steps:
        states=[(0,0)];ids={states[0]:0};rows=[]
        for cut,cost in states:
            ag=Counter()
            for nxt,m,k,n in local(cut):
                if cost+k>a:continue
                key=(nxt,cost+k)
                if key not in ids:ids[key]=len(ids);states.append(key)
                ag[m,ids[key]]+=(-1)**n
            rows.append([(m,j,v) for (m,j),v in ag.items() if v])
        fin={ids[(0,a)]} if (0,a) in ids else set()
    else:
        old,ends,_=colour(a,steps[:-1]);h,delta=steps[-1]
        states=[(0,(0,0,0))];ids={states[0]:0};rows=[]
        for i,stub in states:
            ag=Counter()
            for m,j,v in old[i]:
                for end,new in opts(*stub,h,delta,m):
                    key=(j,new)
                    if key not in ids:ids[key]=len(ids);states.append(key)
                    ag[end,ids[key]]+=v
            rows.append([(m,j,v) for (m,j),v in ag.items() if v])
        fin={ids[j,(0,h,delta)] for j in ends if (j,(0,h,delta)) in ids}
    rows,fin,start=trim(rows,fin,0)
    return trim(*shrink(rows,fin))

def join(a,b):
    A,ae,_=colour(a[0],a[1]);B,be,_=colour(b[0],b[1])
    A=[[(m,j,v) for m,j,v in row] for row in A]
    B=[[[ (j,v) for k,j,v in row if k==m] for m in range(4)] for row in B]
    states=[(0,0)]; ids={states[0]:0};out=[]
    for i,j in states:
        ag=Counter()
        for m,k,v in A[i]:
            for l,u in B[j][m]:
                key=k,l
                if key not in ids:ids[key]=len(ids);states.append(key)
                ag[m.bit_count(),ids[key]]+=u*v
        out.append([(h,n,v) for (h,n),v in ag.items() if v])
    accept={n for n,(i,j) in enumerate(states) if i in ae and j in be}
    return trim(out,accept,0)

if __name__=='__main__':
    import time
    fs=families(); tic=time.perf_counter()
    for i in [0,120,400,800,1100,1400,1600,1900,2100,2270]:
        c,d,a,b=fs[i]; T,end,_=join(a,b);print(i,len(T),sum(map(len,T)),round(time.perf_counter()-tic,3),flush=True)
