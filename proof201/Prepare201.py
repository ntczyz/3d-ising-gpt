"""Fill missing Mathlib prerequisites of GibbsCap28 used by Response201.
Local pinned sources only. Existing files are always reused; output is
written first to a private temporary file, then added by exclusive create.
The 147 overlay already present on this machine includes junctions.
"""
from pathlib import Path
import os,sys,re,shutil,tempfile
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
scratch=Path('E:/Temp/ising201-dependencies')
os.environ['ISING_REPLAY_DIR']=str(scratch)
import Verify136 as lean
base=Path('E:/Temp/ising147-analysis/lib')
assert (base/'Mathlib/Analysis/Calculus/MeanValue.olean').is_file()
lib=lean.mathlib
allow=[p.resolve() for p in [base,lib/'.lake/build/lib',lean.overlay]]
lean.env['LEAN_PATH']=os.pathsep.join(map(str,[base,*lean.paths[3:]]))
def imports(f):
    body=f.read_text(encoding='utf-8-sig')
    return re.findall(r'^import\s+(Mathlib(?:\.\w+)+)',body,re.M)
seen=set()
todo=[]
def scan(mod):
    if mod in seen:return
    seen.add(mod)
    path=Path(*mod.split('.'))
    dest=base/path.with_suffix('.olean')
    if dest.is_file():return
    if not any(dest.resolve().is_relative_to(p) for p in allow):raise ValueError(dest.resolve())
    src=path.with_suffix('.lean')
    for sub in imports(lib/src):scan(sub)
    todo.append((src,dest))
for m in imports(root/'GibbsCap28.lean'):scan(m)
print('new dependencies',len(todo),flush=True)
with tempfile.TemporaryDirectory(dir=scratch) as tmp:
    for j,(src,dest) in enumerate(todo):
        if dest.exists():continue
        obj=Path(tmp)/(str(j)+'.olean')
        status,log=lean.run([lean.compiler,'-j','1','-s','4096','-o',obj,src],lib)
        if status or 'error:' in log or 'sorryAx' in log:
            print(log[:2200]);sys.exit(1)
        dest.parent.mkdir(parents=True,exist_ok=True)
        with obj.open('rb') as a,dest.open('xb') as b:shutil.copyfileobj(a,b)
        if j%10==0 or j==len(todo)-1:print(j+1,src,flush=True)
