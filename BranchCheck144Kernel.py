"""Translation-summed four-spin covariance via exact physical time orderings."""
from functools import cache
from collections import defaultdict
from itertools import product
from math import prod
from pathlib import Path
import json
import sympy as sp
from sympy.polys.fields import field


def words(a=0,b=0):
    if a==b==2:
        yield ()
        return
    for x,y in [(1,0),(0,1),(1,1)]:
        if a+x<=2 and b+y<=2:
            for rest in words(a+x,b+y):
                yield (x+2*y,)+rest


def physical_block(axial,leaves,eigenvalue,lport,rport):
    states=list(product((1,-1),repeat=len(axial)))
    t=sp.Matrix([[prod(1+v*a*b for v,a,b in zip(axial,s,r))*
                  prod(1+w*r[0]*r[j+1] for j,w in enumerate(leaves)) /
                  (len(states)*eigenvalue) for r in states] for s in states])
    unit=sp.eye(len(states))
    right=(unit-t).nullspace()[0]
    left=(unit-t.T).nullspace()[0].T
    left=left/(left*right)[0]
    l=sp.diag(*[s[lport] for s in states])
    r=sp.diag(*[s[rport] for s in states])
    return t,right,left,l,r


def grouped_sum(t,right,left,l,r,x,y):
    unit=sp.eye(t.rows)
    proj=right*left
    inserts={1:l,2:r,3:l*r}
    @cache
    def resolvent(h):
        # In the zero-fugacity-exponent gaps the two interval pairs are
        # disjoint. Their disconnected projector term cancels the replica.
        if h==1:
            return t*(unit-t+proj).inv()-proj
        return h*t*(unit-h*t).inv()
    result=0
    for group in words():
        a=b=0
        row=left
        for i,m in enumerate(group):
            row=row*inserts[m]
            a+=m&1
            b+=m>>1
            if i+1<len(group):
                activity=(x if a==1 else 1)*(y if b==1 else 1)
                row=row*resolvent(activity)
        result+=(row*right)[0]
    return result


def kernel(block,z,w):
    t,r,l,sl,sr=block
    j=sp.kronecker_product
    a=grouped_sum(t,r,l,sl,sr,z,w)
    independent=grouped_sum(j(t,t),j(r,r),j(l,l),j(sl,sp.eye(t.rows)),
                            j(sp.eye(t.rows),sr),z,w)
    return a-independent


def projector_terms(block,replica=False):
    """Collect product-resolvent terms after diagonalising real spin transfers."""
    t,r,l,sl,sr=block
    initial=t
    unit=sp.eye(t.rows)
    rates=list(t.eigenvals())
    assert all(a.is_Rational for a in rates)
    projectors={}
    for rate in rates:
        a=unit
        for other in rates:
            if other!=rate:a=a*(initial-other*unit)/(rate-other)
        projectors[rate]=a
    if replica:
        kron=sp.kronecker_product
        new={}
        for a,pa in projectors.items():
            for b,pb in projectors.items():
                if a*b not in new:new[a*b]=sp.zeros(t.rows**2)
                new[a*b]+=kron(pa,pb)
        projectors=new
        l,r=kron(l,l),kron(r,r)
        sl,sr=kron(sl,unit),kron(unit,sr)
    inserts={1:sl,2:sr,3:sl*sr}
    output=defaultdict(lambda:0)
    for group in words():
        stages=[(l,())]
        a=b=0
        for j,m in enumerate(group):
            a+=m&1
            b+=m>>1
            stages=[(v*inserts[m],factors) for v,factors in stages]
            if j+1==len(group):break
            next_stages=[]
            for v,factors in stages:
                for rate,proj in projectors.items():
                    if a!=1 and b!=1 and rate==1:continue
                    row=v*proj
                    if not any(row):continue
                    if a!=1 and b!=1:
                        next_stages.append((row*(rate/(1-rate)),factors))
                    else:
                        next_stages.append((row,factors+((a==1,b==1,rate),)))
            stages=next_stages
        for v,factors in stages:output[tuple(sorted(factors))]+=(v*r)[0]
    return output


def collect_terms(terms):
    F,z,s=field("z,s",sp.QQ)
    result=F.zero
    for factors,coeff in terms.items():
        if not coeff:continue
        value=F.from_expr(coeff)
        for x,y,rate in factors:
            t=F.from_expr(rate)*(z if x else 1)*(s if y else 1)
            value*=t/(1-t)
        result+=value
    return result


def symbolic(block):
    terms=projector_terms(block)
    replica=projector_terms(block,True)
    independent=collect_terms(replica)
    F=independent.field
    z,s=F.gens
    t,r,l,sl,sr=block
    def two_point(op,variable):
        weights={}
        unit=sp.eye(t.rows)
        rates=list(t.eigenvals())
        for a in rates:
            proj=unit
            for b in rates:
                if a!=b:proj=proj*(t-b*unit)/(a-b)
            weights[F.from_expr(a)]=F.from_expr((l*op*proj*op*r)[0])
        return sum((w*a*variable/(1-a*variable) for a,w in weights.items()),F.zero)
    gl,gr=two_point(sl,z),two_point(sr,s)
    assert independent==z*gl.diff(z)*gr+gl*s*gr.diff(s)+gl*gr
    for labels,amount in replica.items():terms[labels]-=amount
    return collect_terms(terms)


def main():
    assert len(list(words()))==13
    q=sp.Rational
    bare=physical_block([q(3,8)],[],q(1),0,0)
    ladder=physical_block([q(1,2)]*2,[q(9,16)],q(35,32),0,1)
    same=physical_block([q(1,2)]*2,[q(9,16)],q(35,32),0,0)
    from Train144 import rational_kernel
    independent=rational_kernel().as_expr()
    x,s=sp.symbols("z s")
    records=[]
    for z,w in [(q(2,9),q(3,11)),(q(1,3),q(1,3)),(q(1,5),q(2,7))]:
        b=kernel(bare,z,w)
        v=q(3,8)
        base=(1-v*v)*z*w*(1-v*v*z*w)/((1-z*w)*(1-v*z)**2*(1-v*w)**2)
        assert b==base
        across=kernel(ladder,z,w)
        expected=independent.subs({x:z,s:w})
        assert across==expected, (across,expected)
        single=kernel(same,z,w)
        assert single!=across
        records.append({"z":str(z),"w":str(w),"bare":str(b),
                        "ladder_opposite_ports":str(across),"ladder_same_port":str(single)})
        print(z,w,b,across,single,flush=True)
    raw=symbolic(ladder)
    assert raw==raw.field.from_expr(independent)
    orig=symbolic(same)
    assert raw!=orig
    out={"rational_points":records,"opposite_port_rational_identity":True,
         "replica_moving_denominators_cancel_symbolically":True,
         "same_port_coprime_denominator":str(sp.factor(orig.denom.as_expr())),
         "opposite_port_coprime_denominator":str(sp.factor(raw.denom.as_expr()))}
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2)+"\n")


if __name__=="__main__":
    main()
