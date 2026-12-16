"""Third distance row. Six new distances; no extra coefficient as input.
This extends the original positive data but never changes the frozen file.
"""
from pathlib import Path
from hashlib import sha256
import json
from Fast188 import compute
from Check188 import D,coordinates,eval_newton

def main():
    fast=json.loads(Path('Fast188.json').read_bytes())
    assert sha256(Path('Fast188.json').read_bytes()).hexdigest()=='ea525f5b34ea1e725593bd87d5278dc9d6f4fa545e7e50a12046366fa4f7bcbf'
    allrows=compute(r=6,last=20)
    assert allrows['M'][:14]==fast['M']
    for name,box in allrows['boxes'].items():
        for xy,orb in box['orbits'].items():
            assert fast['boxes'][name]['orbits'][xy]['M']==orb['M'][:14]
    vals=[0]+[row[6] for row in allrows['M']]
    p=vals[:]
    p[1]-=1512
    p[2]-=24
    w=coordinates(p,1,12)
    assert all(eval_newton(w,n)==p[n] for n in range(1,len(vals)))
    # n=3..15 is a second, uncorrected set of thirteen seeds.
    assert coordinates(vals,3,12)==w
    assert D(vals[2:],13)==24
    assert D(vals[1:],13)==1200
    assert eval_newton(w,0)+16984==-264432
    print('row',vals[1:],'Newton',w)
    out=Path('Long188.json')
    result=dict(fast_source=allrows['source_sha256'],M=allrows['M'],newton6=w,n_held_out=list(range(14,21)))
    raw=(json.dumps(result,indent=1)+'\n').encode()
    if out.exists() and out.read_bytes()!=raw:raise ValueError('saved data differ')
    out.write_bytes(raw)
    print('sha256',sha256(raw).hexdigest())
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    main()
