"""Audit a round-192 source bundle and its replay records. Stdlib only."""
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
    report=json.loads((root/'Checked192.json').read_text(encoding="utf-8"))
    src=report['sources']
    targets=sorted(p.name for p in root.glob('*192*.lean'))
    require(sorted(report['targets']) == targets, 'Round target list differs from disk')
    require(set(targets) <= src.keys(), 'Missing target')
    require('4.8.0' in report['compiler'], 'Lean version')
    log=(root/'Verified192.log').read_text(encoding='utf-8')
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
    require(all('#print axioms ' in (root/name).read_text(encoding='utf-8') for name in targets),
            'new source without axiom report')
    axioms=set()
    checks=[line for line in log.splitlines() if 'axiom' in line]
    for line in checks:
        if 'does not depend on any axioms' in line:
            continue
        match=re.fullmatch(r"'.+' depends on axioms: \[([^\]]*)\]",line)
        require(match is not None,'unparsed axiom output '+line)
        axioms.update(match[1].split(', '))
    require(axioms <= {'propext','Classical.choice','Quot.sound'},'unapproved axiom')
    require(len(checks)==sum((root/n).read_text(encoding='utf8').count('#print axioms ') for n in src),
            'number of axiom reports differs from source')
    return dict(compiler=report['compiler'],targets=len(targets),sources=len(src),
                axioms=sorted(axioms),
                axiom_reports=sum('axiom' in line for line in log.splitlines()),
                warnings=log.count('warning:'),native=sorted(native),
                lean_log_sha256=digest('Verified192.log'))

if __name__=='__main__':
    print(json.dumps(audit(), indent=2))
