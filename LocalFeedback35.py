"""Width-independent column transfer for the first relative feedback of every band.

Dense colours carry signed edge subgraphs with fixed excess above a matching.
Sparse colours choose one or two edges and change the source of the dense graph.
See LocalFeedback35.md. The marker y counts individual source vertices (x=y²).
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

# (dense excess, ((number of sparse edges, grade change), ...), sign)
leading=[(0, (), 1)]
linear=[(1, (), 1), (0, ((1,0),), 1)]
quadratic=[(2, (), 1), (0, ((1,2),), -1), (0, ((1,-2),), 1),
           (1, ((1,0),), 1), (0, ((1,0),(1,0)), 1),
           (0, ((2,0),), -1), (0, ((1,2),(1,-2)), 1)]

@lru_cache(None)
def local(incoming):
    result=[]
    for rung, right in product(range(2),range(4)):
        degrees=[((incoming>>i)&1)+rung+((right>>i)&1) for i in (0,1)]
        parity=(degrees[0]%2)+2*(degrees[1]%2)
        result.append((right,parity,sum(d//2 for d in degrees),rung+right.bit_count()))
    return result

@lru_cache(None)
def colour(state, spec):
    excess,steps,_=spec
    (cut,used),*sparse=state
    by_end=defaultdict(Counter)
    for out,mask,cost,edges in local(cut):
        if cost+used>excess: continue
        parts=[(mask,((out,used+cost),))]
        for (incoming,already,delta),(count,target) in zip(sparse,steps):
            nxt=[]
            for right,parity,_,add in local(incoming):
                if already+add>count: continue
                for prev,data in parts:
                    cur=prev^parity
                    jump=delta+cur.bit_count()-prev.bit_count()
                    # Incoming stubs have already been counted; right stubs
                    # and future unselected edges bound the remaining grade change.
                    if abs(target-jump)>right.bit_count()+2*(count-already-add): continue
                    nxt.append((cur,data+((right,already+add,jump),)))
            parts=nxt
        for end,data in parts: by_end[end][data]+=(-1)**edges
    return by_end

def initial(spec):
    return ((0,0),)+tuple((0,0,0) for _ in spec[1])

def final(spec):
    return ((0,spec[0]),)+tuple((0,h,j) for h,j in spec[1])

def build(a,b,with_states=False):
    start=(initial(a),initial(b))
    target=(final(a),final(b))
    states=[start]
    index={start:0}
    transitions=[]
    for red,blue in states:
        ra,rb=colour(red,a),colour(blue,b)
        row=Counter()
        for end in ra.keys() & rb.keys():
            for r,u in ra[end].items():
                for s,v in rb[end].items():
                    if u*v==0: continue
                    key=r,s
                    if key not in index:
                        index[key]=len(states)
                        states.append(key)
                    row[index[key],end.bit_count()]+=u*v
        transitions.append([(j,h,n) for (j,h),n in row.items() if n])
    if with_states: return transitions,index.get(target),states
    return transitions,index.get(target)

def families():
    # Both dense colours have identical rules, so exchange equivalent products.
    terms=Counter()
    for mult,one,two in [(1,linear,linear),(2,leading,quadratic)]:
        for a,b in product(one,two):
            key=tuple(sorted([(a[0],a[1],1),(b[0],b[1],1)]))
            terms[key]+=mult*a[2]*b[2]
    return [(coef,*pair) for pair,coef in terms.items() if coef]

def iterate(transitions,target,marker,width):
    cur=[0]*len(transitions)
    cur[0]=1
    values=[]
    for _ in range(width+1):
        values.append(cur[target] if target is not None else 0)
        nxt=[0]*len(cur)
        for n,row in zip(cur,transitions):
            if n:
                for j,h,c in row: nxt[j]+=n*c*marker**h
        cur=nxt
    return values

if __name__=='__main__':
    import sys
    from Feedback35 import calc,ladder
    w=int(sys.argv[1]) if len(sys.argv)>1 else 9
    y=int(sys.argv[2]) if len(sys.argv)>2 else 1
    totals=[0]*(w+1)
    for coef,a,b in families():
        trans,end=build(a,b)
        vals=iterate(trans,end,y,w)
        print(a,b,len(trans),flush=True)
        totals=[s+coef*v for s,v in zip(totals,vals)]
    print(totals,flush=True)
    for k in range(min(7,w)+1):
        assert totals[k]==sum(v*y**(2*j) for j,(_,v) in enumerate(calc(2*k,ladder(k))))

