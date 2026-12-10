"""Exact finite-box jets with signed Kronecker extraction of the longitudinal series."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import json
import time

import numpy as np
import sympy as sp

from Reciprocal135 import common_denominator, first_terms, polynomial, q, recover_from_half
from Reciprocal135_row import coeffs, geometry

root=Path(__file__).resolve().parent


def transfer_maps(L,M,A,B):
    edges,active=geometry(L,M,A,B)
    states={key:np.asarray(sorted(vals),dtype=np.int32) for key,vals in active.items()}
    geometry.cache_clear()
    del active
    slots={key:n for n,key in enumerate(states)}
    ids=[None]*len(states)
    for key,vals in states.items():
        ids[slots[key]]=vals
    updates=[[] for e in edges]
    lookup=np.empty(1<<(L*M),dtype=np.int32)
    # Source in ascending degree. Reversing each edge list permits in-place updates.
    for src,src_id in slots.items():
        a,b=src
        lookup.fill(-1)
        lookup[ids[src_id]]=np.arange(len(ids[src_id]),dtype=np.int32)
        for ei,(da,db,flip) in enumerate(edges):
            dst_id=slots.get((a+da,b+db))
            if dst_id is None:
                continue
            gather=lookup[ids[dst_id]^flip]
            dst=np.nonzero(gather>=0)[0].astype(np.int32)
            if dst.size:
                updates[ei].append((src_id,dst_id,gather[dst],dst))
    for update in updates:
        update.reverse()
    return ids,slots,updates


def logarithm(moments,A,B,mask):
    # D_t log Z with D_t the Euler operator in the two transverse variables.
    vals={}
    for da in range(0,A+1,2):
        for db in range(0,B+1,2):
            if da+db==0:
                continue
            v=(da+db)*moments[da,db]
            for (a,b),old in vals.items():
                if a<=da and b<=db:
                    v-=old*moments[da-a,db-b]
            vals[da,db]=v & mask
    return vals[A,B]


def box_difference(L,M,A,B,terms,bits):
    start=time.monotonic()
    ids,slots,updates=transfer_maps(L,M,A,B)
    pop=np.fromiter((i.bit_count()//2 for i in range(1<<(L*M))),dtype=np.int8)
    shift=[np.asarray([int(k)*bits for k in pop[s]],dtype=object) for s in ids]
    arrays=[np.zeros(len(s),dtype=object) for s in ids]
    arrays[slots[0,0]][0]=1
    mask=(1<<(bits*terms))-1
    delta=0
    for depth in range(1,terms+1):
        for edges in updates:
            for src,dst,src_idx,dst_idx in edges:
                arrays[dst][dst_idx]+=arrays[src][src_idx]
        if depth>=terms-1:
            mom={(a,b):int(arrays[slots[a,b]][0]) for a,b in product(range(0,A+1,2),range(0,B+1,2))}
            delta+=(1 if depth==terms else -1)*logarithm(mom,A,B,mask)
        if depth<terms:
            for arr,dist in zip(arrays,shift):
                np.left_shift(arr,dist,out=arr)
                np.bitwise_and(arr,mask,out=arr)
        if depth in (1,5,10,terms):
            print(f"section {L}x{M}, depth {depth}/{terms}, elapsed {time.monotonic()-start:.1f}s",flush=True)
    return delta & mask


def extract(packed,count,bits):
    base=1<<bits
    result=[]
    for _ in range(count):
        digit=packed%(1<<bits)
        if digit>=base//2:
            digit-=base
        result.append(digit)
        packed=(packed-digit)//base
    return result


def run(j,k,terms):
    # Clear agreement bound through final index. E is number of transverse edges.
    L,M=j+1,k+1
    e=(L-1)*M+L*(M-1)
    s=j+k
    bound=4*(2*s)*2**(terms-1)*(8*e)**(2*s)
    bits=max(144,16*((bound.bit_length()+16)//16))
    assert bound < (1<<(bits-1))
    D=common_denominator(s)
    half=D.degree()//2+1
    assert terms>=half
    packed=0
    for l,m in [(L,M),(L-1,M),(L,M-1),(L-1,M-1)]:
        if l<=0 or m<=0 or (l<=1 and j) or (m<=1 and k):
            continue
        key=root/f"Reciprocal135_box_{l}_{m}_{j}_{k}_{terms}.json"
        if key.exists():
            data=json.loads(key.read_text())
            assert data["bits"]==bits and data["dimensions"]==[l,m,j,k,terms]
            val=int(data["packed"],16)
        else:
            val=box_difference(l,m,2*j,2*k,terms,bits)
            key.write_text(json.dumps({"dimensions":[l,m,j,k,terms],"bits":bits,"packed":hex(val)})+"\n")
        packed+=(-1)**(L-l+M-m)*val
    seq=[Fraction(v,2*s) for v in extract(packed,terms,bits)]
    b=sp.S.Zero if j else -sp.Rational(1,k)
    fun=recover_from_half(D,seq[:half],b)
    nn,dd=map(lambda f:sp.Poly(f,q),sp.fraction(sp.cancel(fun)))
    if dd.eval(0)<0:
        nn,dd=-nn,-dd
    num,den=coeffs(nn),coeffs(dd)
    assert first_terms(num,den,terms-1)==seq
    old=root/f"Reciprocal135_R{j}{k}.json"
    if old.exists():
        data=json.loads(old.read_text())
        assert data["numerator"]==num and data["denominator"]==den
    if s>=7 and (j,k)!=(1,6):
        out={"j":j,"k":k,"grade":s,"variable":"q=tanh(K_long)^2","numerator":num,"denominator":den,
             "longitudinal_coefficients":[str(x) for x in seq],"prefix_used":half,"kronecker_bits":bits,
             "method":"eight free boxes with exact packed integer coefficients and uniform pole-order reconstruction"}
        old.write_text(json.dumps(out,indent=2)+"\n")
    print("denominator",sp.factor(dd.as_expr()),"prefix",[str(v) for v in seq[:7]],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("j",type=int)
    p.add_argument("k",type=int)
    p.add_argument("--terms",type=int,default=21)
    args=p.parse_args()
    run(args.j,args.k,args.terms)
