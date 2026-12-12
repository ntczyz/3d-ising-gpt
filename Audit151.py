"""Audit a round-151 source bundle and its replay records. Stdlib only."""
from hashlib import sha256
from pathlib import Path
import re
import json

root = Path(__file__).resolve().parent

def require(test, msg):
    if not test:
        raise ValueError(msg)

def digest(name):
    return sha256((root / name).read_bytes()).hexdigest()

def audit():
    report=json.loads((root/'Checked151.json').read_text(encoding="utf-8"))
    src=report['sources']
    targets=sorted(p.name for p in root.glob('*151*.lean'))
    require(sorted(report['targets']) == targets, 'Round target list differs from disk')
    require(set(targets) <= src.keys(), 'Missing target')
    require('4.8.0' in report['compiler'], 'Lean version')
    log=(root/'Verified151.log').read_text(encoding='utf-8')
    native=[]
    for name,rec in src.items():
        require(digest(name)==rec['source'], name+' changed since replay')
        for dep,obj in rec.get('deps',{}).items():
            require(src[dep]['object']==obj, name+' dependency mismatch in '+dep)
        for inp,h in rec['inputs'].items():
            require(digest(inp)==h, 'input changed '+inp)
        body=(root/name).read_text(encoding='utf-8-sig')
        plain=re.sub(r"/-[\s\S]*?-/|--[^\n]*", "", body)
        require(not re.search(r'\b(sorry|admit|axiom)\b',plain),name+' placeholder')
        require(not re.search(r'error:|sorryAx',rec['log']),name+' proof error')
        require(name+' exit=0\n'+rec['log'].replace('\r\n','\n') in log, name+' incomplete log')
        if 'Lean.ofReduceBool' in rec['log']:
            native.append(name)
    return dict(compiler=report['compiler'],targets=len(targets),sources=len(src),
                axiom_reports=sum('axiom' in line for line in log.splitlines()),
                warnings=log.count('warning:'),native=sorted(native),
                lean_log_sha256=digest('Verified151.log'))

if __name__=='__main__':
    print(json.dumps(audit(), indent=2))

