"""Reproduce the direct cross-check after Bulk184.py and Diagonal184.py 14."""
from pathlib import Path
from fractions import Fraction
import json
import Return181

root=Path(__file__).resolve().parent

def read(name):
    return json.loads((root/name).read_text(encoding='utf8'))

def run():
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    bulk=read('Bulk184.json')['rows']
    d=read('Diagonal184.json')
    assert len(d['A'])==15
    rows=Return181.solve(14)
    assert len(rows)==13
    leading=read('Renew180.json')['counts']
    real=read('Check182.json')['checks']
    out=[]
    for r in rows:
        m=r['m']
        N=r['N']
        assert N==leading[m] and r['next_N']==leading[m+1]
        A=r['one_peak']+r['two_peaks']-r['chords']
        assert A==d['A'][m]==r['B']-r['next_N']
        assert 2*A==d['after_both'][m]
        if m<=10:
            z=bulk[m-2]
            assert (z['S'],z['T'],z['J'],z['A'],z['N'])==(r['one_peak'],r['two_peaks'],r['chords'],A,N)
        if m<=5:
            assert real[m-2]['gain'][:2]==[N,A]
        err=A-((2*m-3)*r['next_N']-(10*m-16)*N)
        ratio=Fraction(A,m*N)
        out.append(dict(m=m,N=N,A=A,ratio=str(ratio),centered=A-8*m*N,
                        residual=err,renormalized_ratio=str(Fraction(A-8*m*N,N))))
        print(m,N,A,round(float(ratio),6),round(A/N-8*m,6))
    for fn,data in [('Direct184.json',rows),('Cases184.json',out)]:
        (root/fn).write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')

if __name__=='__main__':
    run()
