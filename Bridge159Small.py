"""The exceptional low-degree spaces at radius one, over rational polynomials."""
import sys
sys.dont_write_bytecode=True
import json
from pathlib import Path
from sympy import Matrix,diag,eye,symbols,Poly,QQ,gcd,factor
from Bridge159Common import rev


def corner(c):
    V=Matrix(8,8,lambda i,j:(1+t)**(3-(int(i)^int(j)).bit_count())*(1-t)**(int(i)^int(j)).bit_count())
    D=[(1+t if ((x>>1)^x)&1==0 else 1-t) *
       (1+t if ((x>>2)^(x>>1))&1==0 else 1-t) for x in range(8)]
    H=V*diag(*D)*V
    if c is not None:
        H=diag(*[D[i]*V[c,i] for i in range(8)])*H
    return H.expand()


def division(H,P):
    d=P.trace()
    assert d and P*P==P and (H*P-P*H).expand().is_zero_matrix
    N=(P*H).expand()
    T=(N - P*N.trace()/d).expand()
    assert T.trace().expand()==0
    g=Poly(0,t,domain=QQ)
    for x in T:
        g=gcd(g,Poly(x,t,domain=QQ))
    assert not g.is_zero
    U=T.applyfunc(lambda x:Poly(x,t,domain=QQ).exquo(g).as_expr())
    assert (U*P-U).expand().is_zero_matrix
    return dict(rank=int(d),content=str(factor(g.as_expr())),degree=max(Poly(x,t).degree() for x in U))


if __name__=='__main__':
    t=symbols('t')
    R=Matrix(8,8,lambda i,j:int(int(i)==rev(int(j))))
    G=Matrix(8,8,lambda i,j:int(int(i) == 7-int(j)))
    out=[]
    for c in [0,2]:
        H=corner(c)
        for sign in [-1,1]:
            row=division(H,(eye(8)+sign*R)/2)
            out.append(dict(c=c,reverse=sign,**row))
    H=corner(None)
    for sign in [-1,1]:
        row=division(H,(eye(8)+R)*(eye(8)+sign*G)/4)
        out.append(dict(c=None,reverse=1,global_sign=sign,**row))
    Z=diag(*[(-1)**x.bit_count() for x in range(8)])
    T=Matrix(8,8,lambda i,j:int((int(i)^2)==int(j)))
    E=Z*T*H*T*Z
    assert (H*E-2**12*t**6*(1-t**2)**2*eye(8)).expand().is_zero_matrix
    assert (Z*T*G+G*Z*T).is_zero_matrix and (R*Z*T-Z*T*R).is_zero_matrix
    row=division(E,(eye(8)+R)*(eye(8)+G)/4)
    out.append(dict(c=None,reverse=1,global_sign=1,inverted=True,**row))
    print(out)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
