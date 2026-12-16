"""Reuse the original round 194 compiler and audit for numbered proof directories.
Only the file selection and log names change in disposable copies. Registered
sources and logs are read-only. Supports sibling directories proof196 etc.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parent.parent
opt=argparse.ArgumentParser()
opt.add_argument('--round',type=int,default=195)
action=opt.add_mutually_exclusive_group()
action.add_argument('--work',nargs='*')
action.add_argument('--record',action='store_true')
a=opt.parse_args()
num=str(a.round)
src=root/('proof'+num)
if not src.is_dir():raise SystemExit('Missing proof directory')
cache=Path(os.environ.get('ISING_PROOF_CACHE','E:/Temp/ising-rounds'))/num
cache.mkdir(parents=True,exist_ok=True)
targets=sorted(src.glob('*'+num+'*.lean'))
if not targets:raise SystemExit('No Lean targets')
def stage_file(p,stage,seen):
    if p.name in seen:
        if seen[p.name]!=p:raise ValueError('Ambiguous import '+p.name)
        return
    seen[p.name]=p
    shutil.copy2(p,stage/p.name)
    for mod in re.findall(r'^import\s+(\w+)\s*$',p.read_text(encoding='utf-8-sig'),re.M):
        name=mod+'.lean'
        candidates=[f for f in [root/name,*root.glob('proof[0-9]*/'+name)] if f.is_file()]
        if len(candidates)!=1:raise ValueError('Unresolved project import '+mod)
        stage_file(candidates[0],stage,seen)
with tempfile.TemporaryDirectory(dir=cache) as tmp:
    stage=Path(tmp) if a.work is None else cache/'src'
    stage.mkdir(exist_ok=True)
    for n in ['Replay194.py','Audit194.py']:
        text=(root/n).read_text(encoding='utf8')
        for stem in ('*194*.lean','Checked194.json','Verified194.log'):
            assert stem in text
            text=text.replace(stem,stem.replace('194',num))
        (stage/n).write_text(text,encoding='utf8')
    shutil.copy2(root/'Verify136.py',stage/'Verify136.py')
    seen={}
    for p in targets:stage_file(p,stage,seen)
    if a.work and not set(a.work)<={p.stem for p in targets}:raise ValueError('Unknown module')
    cmd=[sys.executable,'-B','-X','utf8']
    extra=['--continue',*a.work] if a.work is not None else []
    env={**os.environ,'ISING_REPLAY_DIR':str(stage/'build')}
    ret=subprocess.run([*cmd,'Replay194.py',*extra],cwd=stage,env=env)
    if ret.returncode or a.work:raise SystemExit(ret.returncode)
    subprocess.run([*cmd,'Audit194.py'],cwd=stage,check=True)
    if a.work is not None:raise SystemExit(0)
    names=['Checked'+num+'.json','Verified'+num+'.log']
    if a.record and any((src/name).exists() for name in names):raise FileExistsError('Record already present')
    for name in names:
        data=(stage/name).read_bytes()
        if a.record:
            with (src/name).open('xb') as out:out.write(data)
        elif (src/name).read_bytes()!=data:raise ValueError('Record mismatch '+name)
