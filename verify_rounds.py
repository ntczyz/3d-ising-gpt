"""Audit Lean rounds 149–212 offline. Optionally replay in a temporary directory."""
import argparse
from hashlib import sha256
import importlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ROUNDS = range(149, 213)
NATIVE = {"Tropical149Next.lean", "Mirror150Gap.lean"}
STANDARD = {"Classical.choice", "Quot.sound", "propext"}


def packages(number):
    # Round 194 has two independent target lists, both called Checked194.json.
    if number <= 194:
        yield ROOT
    if number >= 194:
        yield ROOT / f"proof{number}"


def source_paths():
    paths = {}
    for folder in (ROOT, *sorted(ROOT.glob("proof[0-9]*"))):
        for path in folder.glob("*.lean"):
            if path.name in paths:
                raise ValueError(f"Ambiguous module {paths[path.name]} and {path}")
            paths[path.name] = path
    return paths


def check_package(number, folder, record, paths):
    """Check the archived inputs and reports without running a compiler."""
    log = (folder / f"Verified{number}.log").read_text(encoding="utf-8")
    sources = record["sources"]
    targets = record["targets"]
    actual = sorted(p.name for p in folder.glob(f"*{number}*.lean"))
    if not actual or sorted(targets) != actual or not set(targets) <= sources.keys():
        raise ValueError(f"Round {number} has an incomplete target list in {folder}")
    if not record["compiler"].startswith("Lean (version 4.8.0,"):
        raise ValueError(f"Wrong Lean version in {folder}")
    expected = []
    for name, item in sources.items():
        path = paths[name]
        data = path.read_bytes()
        if sha256(data).hexdigest() != item["source"]:
            raise ValueError(f"Changed source {path}")
        body = data.decode("utf-8-sig")
        plain = re.sub(r"/-[\s\S]*?-/|--[^\n]*", "", body)
        if re.search(r"\b(sorry|admit|axiom)\b", plain):
            raise ValueError(f"Unfinished proof or new axiom in {name}")
        imports = {m + ".lean" for m in re.findall(r"^import\s+([\w.]+)", plain, re.M)
                   if m + ".lean" in paths}
        if imports != item["deps"].keys():
            raise ValueError(f"Incorrect import list in {name}")
        for dep, obj in item["deps"].items():
            if dep not in sources or sources[dep]["object"] != obj:
                raise ValueError(f"Inconsistent dependency {name} -> {dep}")
        if item["inputs"] or re.search(r'\binclude_str\s+"', plain):
            raise ValueError(f"Unexpected external input in {name}")
        output = item["log"].replace("\r\n", "\n")
        expected.append(f"{name} exit=0\n{output}")
        if any(t in output for t in ("error:", "warning:", "sorryAx", "Lean.ofReduceBool")):
            raise ValueError(f"Unexpected compiler output for {name}")
        checks = [line for line in output.splitlines() if "axiom" in line]
        if (not checks and name in targets) or len(checks) != body.count("#print axioms "):
            raise ValueError(f"Incorrect axiom report count for {name}")
        for line in checks:
            if re.fullmatch(r"'.+' does not depend on any axioms", line):
                continue
            match = re.fullmatch(r"'.+' depends on axioms: \[([^\]]*)\]", line)
            if not match or not set(match[1].split(", ")) <= STANDARD:
                raise ValueError(f"Unexpected axiom report for {name}: {line}")
    if log != record["compiler"] + "\n\n" + "\n".join(expected):
        raise ValueError(f"Log and manifest disagree in {folder}/Verified{number}.log")


def audit(rounds):
    paths = source_paths()
    sources = {}
    targets = set()
    reports = 0
    for number in rounds:
        for folder in packages(number):
            record = json.loads((folder / f"Checked{number}.json").read_bytes())
            if folder == ROOT:
                info = importlib.import_module(f"Audit{number}").audit()
                if info["warnings"] or set(info["native"]) != NATIVE.intersection(record["sources"]):
                    raise ValueError(f"Unexpected warnings or native dependencies in round {number}")
            if number >= 188:
                check_package(number, folder, record, paths)
            for name, entry in record["sources"].items():
                previous = sources.setdefault(name, set(entry["deps"]))
                if previous != set(entry["deps"]):
                    raise ValueError(f"Inconsistent dependencies for {name}")
            targets.update(record["targets"])
            native = sorted(NATIVE.intersection(record["sources"]))
            label = f"{number}" if folder == ROOT else f"{number} ({folder.name})"
            print(f"{label} OK  targets={len(record['targets'])}  sources={len(record['sources'])}  "
                  f"warnings=0  native={native}", flush=True)
            reports += 1
    print(f"Audit OK: {len(rounds)} rounds, {reports} manifests, {len(targets)} targets, "
          f"{len(sources)} distinct local Lean sources including dependencies.", flush=True)
    return sources


def compile_sources(sources):
    # Resolve relative Lake paths before moving the compiler into scratch.
    lean = os.environ.get("LEAN_BIN", "lean")
    lean = str(Path(shutil.which(lean) or lean).absolute())
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    if "version 4.8.0," not in version:
        raise SystemExit(f"Expected Lean 4.8.0, got {version}")
    print(version, flush=True)
    paths = source_paths()
    with tempfile.TemporaryDirectory(prefix="ising-replay-") as scratch:
        env = os.environ.copy()
        search = [str(Path(p).absolute()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([scratch, *search])
        # The archived modules use unqualified imports, even across proof directories.
        for name in sources:
            shutil.copyfile(paths[name], Path(scratch) / name)
        pending = set(sources)
        while pending:
            ready = sorted(n for n in pending if not (sources[n] & pending))
            if not ready:
                raise ValueError("Cycle in local import graph")
            for name in ready:
                obj = Path(scratch) / Path(name).with_suffix(".olean").name
                result = subprocess.run(
                    [lean, "-j", "1", "-s", "4096", "-o", str(obj), name],
                    env=env, cwd=scratch, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                )
                log = result.stdout.decode("utf-8", errors="replace")
                if (result.returncode or not obj.is_file() or
                        any(t in log for t in ("error:", "sorryAx", "warning:")) or
                        ("Lean.ofReduceBool" in log) != (name in NATIVE)):
                    raise SystemExit(f"Replay failed for {name}\n{log}")
                print(f"Lean OK  {name}", flush=True)
                pending.remove(name)
    print(f"Rebuilt {len(sources)} modules. Archived logs unchanged.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rounds", type=int, nargs="*", metavar="ROUND",
                        help="one or more rounds in 149–212, default all")
    parser.add_argument("--replay", action="store_true", help="also recompile via Lean 4.8.0")
    args = parser.parse_args()
    if any(n not in ROUNDS for n in args.rounds):
        parser.error("expected a round between 149 and 212")
    modules = audit(sorted(set(args.rounds)) or ROUNDS)
    if args.replay:
        compile_sources(modules)
