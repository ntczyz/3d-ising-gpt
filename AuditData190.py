"""Check every recorded table, the dimension nodes and inputs to Numeric190."""
from fractions import Fraction
from math import comb
from pathlib import Path
import re
import json
from Audit190 import digest,require
from Rebuild190 import checks
root=Path(__file__).resolve().parent

def data(stem):
    return json.loads((root/(stem+'190.json')).read_bytes())

def audit():
    runs=data('RebuiltFull')
    plan=checks+[('Compact190 --long','CompactLong'),('Feedback190 --deep','FeedbackDeep')]
    require(len(plan)==len(runs),'wrong number of rebuilt tables')
    for rec,(call,stem) in zip(runs,plan):
        name=stem+'190.json'
        require(call.split()==[rec['script']]+rec['args'] and
                rec['data']=={name:digest(name)},'data mismatch '+name)
    a=data('OrbitLong')
    b=data('CompactLong')
    z=data('Sum')
    require(len(a['rows'])==len(b['rows'])==8,'wrong number of degrees')
    for k,(x,y) in enumerate(zip(a['rows'],b['rows'])):
        require(x['degree']==y['degree']==2*k+1 and
                x['values']==y['values'] and len(x['values'])==8 and
                x['newton']==y['newton'] and len(x['newton'])==k+1,'node mismatch')
        require(x['values']==[sum(comb(d,j)*v for j,v in enumerate(x['newton'])) for d in range(8)],'forward difference')
        require(x['values'][1]==b['independent_2d'][k] and
                x['values'][2]==b['independent_3d'][k]==z['jets_odd_1_to_15'][k],'grid checks')
    deep=data('FeedbackDeep')
    txt=(root/'Numeric190.lean').read_text(encoding='utf8')
    coeffs=[(int(i),int(j)) for i,j in re.findall(r'\((-?\d+)\)\*t\^(\d+)',txt)]
    require(coeffs==[(deep['records'][str(k)][-1],2*k+3) for k in range(1,23)],'Lean inputs for second family')
    require(re.search(r'def b .*? := (\d+)',txt)[1]==str(deep['green_row']),'green input')
    require(re.search(r'def t .*? := (\d+/\d+)',txt)[1]==deep['t']==z['near_t'],'temperature input')
    x=Fraction(deep['t'])
    require(sum(i*x**j for i,j in coeffs)==Fraction(deep['feedback']),'second family sum')
    allrows=[v for tab in data('Marks').values() for v in tab.values()]
    return dict(rebuilt_tables=len(runs),order15_nodes=64,lean_feedback_inputs=len(coeffs),
                deletion_histories=sum(v['histories'] for v in allrows),
                cancelled_supports=sum(v['discarded_supports'] for v in allrows))
if __name__=='__main__':
    print(json.dumps(audit(),indent=2))
