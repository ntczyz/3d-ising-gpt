"""Uniform control of the first feedback after leaving a bond ball.
All arithmetic is rational. --deep extends the radii used in the proof.
"""
from NextShell190 import records
from Lens190 import density
from CheckOrbit190 import save
from math import comb
from fractions import Fraction as F
from pathlib import Path
import json
import sys

def check(K):
    raw=json.loads(Path('NextShellLong190.json').read_bytes())['3']['series']
    S={int(k):v for k,v in raw.items()}
    if K>15:
        fresh=records(3,K)
        assert all(fresh[r]==s for r,s in S.items())
        S=fresh
    X=density(3,K)
    assert all(X[r][2]==s[0] for r,s in S.items())
    t=F(109,500)
    m=K+1
    h=m+1
    B=sum(comb(h,j)**2*comb(2*j,j) for j in range(h+1))
    # p_r is an overcount by allowing either arm to make the one detour.
    first=F(8,3)*B*t**(2*m+3)
    pos_ratio=9*t*t*F(m+3,m+2)**2
    neg_ratio=9*t*t*F(4*m+9,4*m+5)
    assert max(pos_ratio,neg_ratio)<1
    pos=6*(m+2)**2*first/(1-pos_ratio)
    neg=(4*m+5)*first/(1-neg_ratio)
    total=sum(s[4]*t**(2*r+3) for r,s in S.items())
    old=json.loads(Path('Sum190.json').read_bytes())
    a=F(old['lower_sum_1e20'],10**20)+total-neg
    b=F(old['upper_sum_1e20'],10**20)+total+pos
    info=dict(radius=K,t=str(t),records=S,green_row=B,pos_ratio=str(pos_ratio),
             neg_ratio=str(neg_ratio),positive_tail=str(pos),negative_tail=str(neg),
             feedback=str(total),sum_lower_1e14=int(a*10**14),sum_upper_1e14=int(b*10**14)+1)
    print(K,float(total),float(neg),float(pos),info['sum_lower_1e14'],info['sum_upper_1e14'],flush=True)
    if K==15: assert F(3046248924,10**10)<a<b<F(3046536055,10**10)
    save('Feedback' if K==15 else 'FeedbackDeep',info)
if __name__=='__main__':check(22 if '--deep' in sys.argv else 15)
