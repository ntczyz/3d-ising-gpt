"""Rebuild and byte-compare round 190 data. Keep the resource-intensive test optional."""
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import json
import os
import subprocess
import sys

root = Path(__file__).resolve().parent
checks = [
    ('CheckOrbit190','Orbit'),
    ('Sweep190','Sweep'),
    ('Walk190','Walk'),
    ('Quartet190','Quartet'),
    ('Axes190','Axes'),
    ('Transfer190','Transfer'),
    ('Transfer190 --long','TransferLong'),
    ('Avoid190','Avoid'),
    ('Compact190','Compact'),
    ('Lens190','Lens'),
    ('Sum190','Sum'),
    ('Rib190','Rib'),
    ('Prefix190','Prefix'),
    ('NextShell190','NextShell'),
    ('NextShell190 --long','NextShellLong'),
    ('BallSpin190','BallSpin'),
    ('BallSpin190 --long','BallSpinLong'),
    ('Feedback190','Feedback'),
    ('Marks190','Marks'),
]

def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--full', action='store_true', help='also check dimension polynomials to order 15 (slow)')
    p.add_argument('--original',action='store_true',help='also replay uncompressed order 15 (very slow)')
    p.add_argument('--only', nargs='+', help='script stems, e.g. CheckOrbit190')
    args = p.parse_args()
    if not __debug__:
        raise RuntimeError('assertions required')
    selected = [(cmd.split(), names) for cmd, names in checks]
    if args.full:
        selected.append((['Compact190','--long'],'CompactLong'))
        selected.append((['Feedback190','--deep'],'FeedbackDeep'))
    if args.original:
        selected.append((['CheckOrbit190','--long'],'OrbitLong'))
    if args.only:
        if set(args.only) - {a[0] for a,n in selected}:
            p.error('unknown script')
        selected = [(a,n) for a,n in selected if a[0] in args.only]
    env = dict(os.environ, OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', OMP_NUM_THREADS='1')
    records = []
    for (name, *flags), outputs in selected:
        files = [root/(x+'190.json') for x in outputs.split()]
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
    if not args.original and (not args.only or args.only==['Feedback190']):
        (root/('RebuiltFeedback190.json' if args.only else ('RebuiltFull190.json' if args.full else 'Rebuilt190.json'))).write_bytes((json.dumps(records,indent=2)+'\n').encode())
if __name__=='__main__':
    main()
