"""Compile each requested local source and record its inputs and axiom output."""
import hashlib
import json
import os
from pathlib import Path
import re
import sys

os.environ.setdefault("ISING_REPLAY_DIR", "E:/Temp/ising-replay187")
import Verify136 as lean

root = Path(__file__).resolve().parent
analysis = Path("E:/Temp/ising147-analysis/lib")
if (analysis / "Mathlib/Analysis/Calculus/MeanValue.olean").exists():
    lean.env["LEAN_PATH"] = os.pathsep.join(map(str, [lean.objects, analysis, *lean.paths[3:]]))
resume = sys.argv[1:] == ["--continue"]
names = [] if resume else sys.argv[1:]
report = root/"Checked187.json"
previous = json.loads(report.read_text(encoding="utf-8"))["sources"] if resume and report.exists() else {}
progress = lean.objects.parent / "progress.json"
if resume and progress.exists():
    previous.update(json.loads(progress.read_text(encoding="utf-8")))
targets = [root / (n + ".lean") for n in names] or sorted(root.glob("*187*.lean"))
verified = {}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def compile_file(path):
    if path.name in verified:
        return
    body = path.read_text(encoding="utf-8-sig")
    plain = re.sub(r"/-[\s\S]*?-/|--[^\n]*", "", body)
    if re.search(r"\b(sorry|axiom|admit)\b", plain):
        raise ValueError(path.name + " includes an unfinished proof or an added axiom")
    deps = {}
    for module in re.findall(r"^import\s+([\w.]+)", plain, re.M):
        dep = root / (module + ".lean")
        if dep.exists():
            compile_file(dep)
            deps[dep.name] = verified[dep.name]["object"]
    inputs = {n: digest(root/n) for n in re.findall(r'include_str\s+"([^"]+)"', body)}
    source = digest(path)
    obj = lean.objects / (path.stem + ".olean")
    old = previous.get(path.name, {})
    if (old.get("source")==source and old.get("inputs")==inputs and old.get("deps",{})==deps
            and obj.exists() and old.get("object")==digest(obj)):
        verified[path.name] = old
        return
    launch = [lean.compiler, "-j", "1", "-s", "4096", "-o", obj, path]
    shared = root / "checkpoints" / "lean_serial.py"
    if os.environ.get("ISING_CAPPED_187") == "1":
        shared = root / "Limited187.py"
    if os.name == "nt" and shared.is_file():
        launch = [sys.executable, shared, *launch]
    rc, out = lean.run(launch, root)
    if rc or "error:" in out or "sorryAx" in out:
        print(out.encode("ascii", "backslashreplace").decode())
        raise SystemExit(1)
    assert source == digest(path)
    verified[path.name] = dict(source=source, inputs=inputs, deps=deps, object=digest(obj), log=out)
    if resume:
        previous.update(verified)
        progress.write_text(json.dumps(previous),encoding="utf-8")
    print(path.name, flush=True)

for target in targets:
    compile_file(target)
if not names:
    rc, version = lean.run([lean.compiler, "--version"], root)
    assert not rc and "4.8.0" in version
    (root/"Checked187.json").write_text(json.dumps(
        dict(compiler=version.strip(), targets=[p.name for p in targets], sources=verified),
        indent=2, ensure_ascii=False), encoding="utf-8")
    (root/"Verified187.log").write_text(version+"\n"+"\n".join(
        name+" exit=0\n"+row["log"] for name,row in verified.items()), encoding="utf-8")
