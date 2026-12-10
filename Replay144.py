"""Rebuild round 144 and hash sources, imported local modules and embedded data."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

os.environ.setdefault("ISING_REPLAY_DIR", "E:/Temp/ising-replay144")
import Verify136 as lean

ROOT = Path(__file__).resolve().parent
REPORT = ROOT / "Checked144.json"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    rc, version = lean.run([lean.compiler, "--version"], ROOT)
    assert rc == 0 and "4.8.0" in version
    old = {}
    if sys.argv[1:] == ["--continue"] and REPORT.exists():
        previous = json.loads(REPORT.read_text(encoding="utf-8"))
        if previous["compiler"] == version.strip():
            old = previous["modules"]
    targets = sorted(path.name for path in ROOT.glob("*144*.lean"))
    checked = {}
    log = ROOT / "Replay144.log"
    if not old:
        log.write_text(version, encoding="utf-8")

    def verify(name):
        if name in checked:
            return
        path = ROOT / name
        body = path.read_text(encoding="utf-8-sig")
        deps = [mod+".lean" for mod in re.findall(r"^import\s+([\w.]+)", body, re.M)
                if (ROOT/(mod+".lean")).is_file()]
        for dep in deps:
            verify(dep)
        inputs = {p:digest(ROOT/p) for p in re.findall(r'include_str\s+"([^"]+)"', body)}
        fingerprint = dict(source=digest(path), inputs=inputs,
                           imports={d:checked[d]["fingerprint"] for d in deps})
        key = sha256(json.dumps(fingerprint, sort_keys=True).encode()).hexdigest()
        obj = lean.objects / (path.stem+".olean")
        cached = old.get(name, {})
        if cached.get("fingerprint") == key and obj.exists() and cached.get("object") == digest(obj):
            checked[name] = cached
            return
        plain = re.sub(r"/-[\s\S]*?-/|--[^\n]*", "", body)
        assert not re.search(r"\b(sorry|admit|axiom)\b", plain), name
        # include_str resolves its own directory from the source argument.
        rc, out = lean.run([lean.compiler, "-j", "1", "-o", obj, path], ROOT)
        with log.open("a", encoding="utf-8") as handle:
            handle.write(f"\n{name} exit={rc}\n{out}")
        if rc or "sorryAx" in out or "error:" in out:
            raise RuntimeError(f"See {log.name}, module {name}")
        assert fingerprint["source"] == digest(path)
        assert all(digest(ROOT/p)==h for p,h in inputs.items())
        checked[name] = dict(fingerprint=key, object=digest(obj), **fingerprint,
                             native_decision="native_decide" in plain or "Lean.ofReduceBool" in out)
        print(name, flush=True)
        REPORT.write_text(json.dumps(dict(compiler=version.strip(), targets=targets, modules=checked),
                                     indent=2)+"\n", encoding="utf-8")

    for name in targets:
        verify(name)
    REPORT.write_text(json.dumps(dict(compiler=version.strip(), targets=targets, modules=checked),
                                 indent=2)+"\n", encoding="utf-8")
    records = re.split(r"(?m)^(\w+\.lean) exit=(\d+)\n", log.read_text(encoding="utf-8"))
    last = {name:(code,body) for name,code,body in zip(records[1::3],records[2::3],records[3::3])}
    assert all(last[name][0]=="0" for name in checked)
    for name in ("FilmCut144.lean", "BranchApprox144.lean", "XYBalance144.lean"):
        if name in checked:
            (ROOT/Path(name).with_suffix(".log")).write_text(last[name][1].strip()+"\n",encoding="utf-8")
    (ROOT/"Verified144.log").write_text(version+"\n"+"".join(
        f"\n{name} exit=0\n{last[name][1].strip()}\n" for name in checked),encoding="utf-8")
    print(f"{len(targets)} targets, {len(checked)} including dependencies", flush=True)


if __name__ == "__main__":
    main()
