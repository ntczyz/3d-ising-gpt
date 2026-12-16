"""Rebuild and byte-compare round 189 data. Keep the resource-intensive test optional."""
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import json
import os
import subprocess
import sys

root = Path(__file__).resolve().parent
checks = [
    ('Build189', 'Band Mode Spin'),
    ('CheckExcess189', 'Excess'),
    ('CheckPlane189', 'Plane'),
    ('CheckSlab189', 'Slab'),
    ('CheckRadius189', 'Radius'),
    ('Winding189', 'Winding'),
    ('Trace189', 'Trace'),
    ('CheckPlanar189', 'Planar'),
    ('CheckTree189', 'Tree'),
    ('Cylinder189', 'Cylinder'),
    ('Alternate189', 'Alternate'),
    ('CheckFront189', 'Front'),
]

def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--full', action='store_true', help='also use SymPy and order 15')
    p.add_argument('--only', nargs='+', help='script stems, e.g. CheckSlab189')
    args = p.parse_args()
    if not __debug__:
        raise RuntimeError('assertions required')
    selected = [(cmd.split(), names) for cmd, names in checks]
    if args.full:
        selected = [(a+['--sympy'] if a[0]=='CheckPlane189' else a, n) for a,n in selected]
        selected.append((['CheckSlab189','--long'],'SlabLong'))
    if args.only:
        if set(args.only) - {a[0] for a,n in selected}:
            p.error('unknown script')
        selected = [(a,n) for a,n in selected if a[0] in args.only]
    env = dict(os.environ, OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', OMP_NUM_THREADS='1')
    records = []
    for (name, *flags), outputs in selected:
        files = [root/(x+'189.json') for x in outputs.split()]
        expected = {f.name:f.read_bytes() for f in files if f.exists()}
        print('checking', name, *flags, flush=True)
        cmd = [sys.executable, '-B','-X','utf8',name+'.py',*flags]
        done = subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if done.returncode:
            print(done.stdout.decode('utf8',errors='replace'),flush=True)
            raise SystemExit(done.returncode)
        if any(f.read_bytes()!=expected[f.name] for f in files if f.name in expected):
            raise ValueError(name+' changed a saved result')
        records.append({'script':name, 'args':flags,
                        'data':{f.name:sha256(f.read_bytes()).hexdigest() for f in files}})
    print('checks',len(records),'tables',sum(len(r['data']) for r in records))
    if not args.only and args.full:
        (root/'Rebuilt189.json').write_bytes((json.dumps(records,indent=2)+'\n').encode())
if __name__=='__main__':
    main()
