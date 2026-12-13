"""Audit independently generated coefficients; stdlib only."""
from pathlib import Path
from fractions import Fraction
import json
root=Path(__file__).resolve().parent
def read(f):return json.loads((root/f).read_text(encoding="utf8"))
def main():
    assert __debug__
    y=read("Response185.json")
    w=read("Cut185.json")
    s=read("Symbol185.json")
    past=read("Cases184.json")
    low=read("Check182.json")["checks"]
    assert [i['m'] for i in y]==[i['m'] for i in w]==list(range(2,11))
    out=[]
    for t,g in zip(y,w):
        m=t['m']; N,A,C=g['gain']
        assert (N,A,C)==(t['N'],t['A'],t['C'])
        assert [N,A,C]==low[m-2]['gain'] if m<=5 else True
        assert past[m-2]['N']==N and past[m-2]['A']==A
        assert C==t['raw']-(3*N if m>2 else 0)
        u=Fraction(A,N)-8*m
        v=Fraction(C,N)-32*m*(m-1)-88*m-8*(m+1)*u
        assert N*u==t['rho_num']
        assert N*v==t['second_num']==g['after_88']
        assert v+m*88==Fraction(g['drift_numerator'],N)
        assert g['drift_denominator']==N*m
        print(m,N,A,C,round(C/(N*m*m),5),round(float(v),5))
        out.append(dict(m=m,N=N,A=A,C=C,first=str(u),second=str(v),
                        scaled=str(Fraction(C,m*m*N))))
    mass=lambda k:s[k]['mass']
    assert mass('F')==8*mass('Z')
    assert mass('G')*9+mass('J')==88*81
    assert mass('W')*3+mass('bridge')==36*9
    (root/'Checks185.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
