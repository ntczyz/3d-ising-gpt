"""Replay the round from source and record embedded inputs and trust dependencies."""
import hashlib
import json
import os
from pathlib import Path
import re
os.environ.setdefault("ISING_REPLAY_DIR", "E:/Temp/ising-replay146")
import Verify136 as lean

root = Path(__file__).resolve().parent
report = root / "Checked146.json"
verified = json.loads(report.read_text(encoding="utf-8"))["sources"] if report.exists() else {}
code, version = lean.run([lean.compiler, "--version"], root)
assert code == 0 and "4.8.0" in version
targets = sorted(p.name for p in root.glob("*146*.lean"))
done = {}

def hashfile(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def verify(name):
    if name in done:
        return
    p = root/name
    body = p.read_text(encoding="utf-8-sig")
    plain = re.sub(r"/-[\s\S]*?-/|--[^\n]*", "", body)
    assert not re.search(r"\b(sorry|axiom|admit)\b", plain)
    deps = [s+".lean" for s in re.findall(r"^import\s+([\w.]+)",body,re.M)
            if (root/(s+".lean")).exists()]
    for d in deps:
        verify(d)
    inputs = {s:hashfile(root/s) for s in re.findall(r'include_str\s+"([^"]+)"',body)}
    key = dict(source=hashfile(p), inputs=inputs, deps={d:done[d]["fingerprint"] for d in deps})
    fingerprint = hashlib.sha256(json.dumps(key,sort_keys=True).encode()).hexdigest()
    old = verified.get(name,{})
    obj = lean.objects/(p.stem+".olean")
    if old.get("fingerprint")==fingerprint and obj.exists() and hashfile(obj)==old["object"]:
        done[name]=old
        return
    rc,out=lean.run([lean.compiler,"-j","1","-o",obj,p],root)
    if rc or "error:" in out or "sorryAx" in out:
        raise RuntimeError(out.encode("ascii","backslashreplace").decode())
    assert key["source"]==hashfile(p)
    done[name]=dict(**key,fingerprint=fingerprint,object=hashfile(obj),log=out)
    verified[name]=done[name]
    report.write_text(json.dumps(dict(compiler=version.strip(),targets=targets,sources=verified),
                                 indent=2,ensure_ascii=False),encoding="utf-8")
    print(p.name,flush=True)

for target in targets:
    verify(target)
report.write_text(json.dumps(dict(compiler=version.strip(),targets=targets,sources=done),
                            indent=2,ensure_ascii=False),encoding="utf-8")
(root/"Verified146.log").write_text(version+"\n"+"\n".join(
    f"{s} exit=0\n{d['log']}" for s,d in done.items()),encoding="utf-8")
for local in ("PairObstruction146.lean", "PairFlight146.lean"):
    (root/Path(local).with_suffix(".log")).write_text(done[local]["log"],encoding="utf-8")
print(f"{len(targets)} targets, {len(done)} including dependencies",flush=True)
