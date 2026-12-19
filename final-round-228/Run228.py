"""Run in the final-round-228 directory. Python 3.9+.

python -B Run228.py --files-only  (offline integrity and coverage checks)
lake env python -B Run228.py      (rebuild the two portable files)
lake env python -B Run228.py --modules  (rebuild all 47 source modules)
"""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = HERE / "modules"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PRESSURE = "IsingPressure"
CRITICAL = "IsingCritical"
EXPECTED = {
    PRESSURE: "d79cbe7467fed8dfd64e0475cea660aa0efca51d47794eb6246fed867a992109",
    CRITICAL: "444c9397c3bedc93e11f8f3ec79f4124ca64da16569934e16c5b885f14d53d27",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def reports(log):
    require(not re.search(r"error:|warning:|sorryAx|ofReduceBool|Lean\.ofReduce", log),
            "Unexpected Lean diagnostic or axiom in transcript")
    rows = re.findall(r"^'(.+)' depends on axioms: \[([^\]]+)\]", log, re.M)
    require(len(rows) == log.count("depends on axioms:"), "Unrecognized axiom report")
    out = Counter()
    for name, raw in rows:
        axioms = tuple(sorted(raw.split(", ")))
        require(set(axioms) <= ALLOWED, f"{name} uses {axioms}")
        out[name, axioms] += 1
    return out


def check_files():
    listed = set()
    for line in (HERE / "SHA256SUMS").read_text("utf8").splitlines():
        digest, name = line.split("  ", 1)
        require(re.fullmatch(r"(?:modules/)?[\w.-]+", name) and name not in listed,
                "Invalid manifest entry: " + name)
        path = (HERE / name).resolve()
        require(path.is_relative_to(HERE) and path.is_file() and sha(path) == digest,
                "Missing file or digest mismatch: " + name)
        listed.add(name)
    require({"Run228.py", "modules/Checked228.json", "modules/Verified228.log",
             "IsingPressure.lean", "IsingCritical.lean"} <= listed, "Incomplete manifest")
    print(f"SHA-256 OK for {len(listed)} listed files")
    texts = {}
    for name, digest in EXPECTED.items():
        path = HERE / (name + ".lean")
        require(sha(path) == digest, f"Modified proof: {name}")
        code = path.read_text("utf8")
        texts[name] = code
        for dep in re.findall(r"^import +(\S+)", code, re.M):
            require(dep.startswith("Mathlib.") or (name == CRITICAL and dep == PRESSURE),
                    "Unexpected import: " + dep)

    record = json.loads((MODULES / "Checked228.json").read_bytes())
    src = record["sources"]
    require(len(src) == 47 and len(record["targets"]) == 43, "Module count mismatch")
    require(set(record["targets"]) == {x for x in src if x.endswith("228.lean")},
            "Module target mismatch")
    combined = "\n".join(texts.values())
    replayed, archived = {}, Counter()
    for name, item in src.items():
        require(re.fullmatch(r"\w+\.lean", name) and "modules/" + name in listed,
                "Unlisted module: " + name)
        path = MODULES / name
        require(sha(path) == item["source"], "Source hash mismatch: " + name)
        for dep, digest in item["deps"].items():
            require(replayed.get(dep) == digest, "Dependency mismatch: " + dep)
        replayed[name] = item["object"]
        body = re.sub(r"^import +[\w.]+[ \t]*\n", "", path.read_text("utf-8-sig"), flags=re.M)
        part = f"/- {name} -/\nsection\n{body.strip()}\nend\n"
        require(combined.count(part) == 1, "Module differs from portable file: " + name)
        archived.update(reports(item["log"]))
    modular = (MODULES / "Verified228.log").read_text("utf8")
    require(len(re.findall(r"^\w+\.lean exit=0$", modular, re.M)) == len(src),
            "Incomplete module replay log")
    full = reports((HERE / "IsingCritical.log").read_text("utf8"))
    p = reports((HERE / "IsingPressure.log").read_text("utf8"))
    require(archived == reports(modular) == full, "Disagreement between archived logs")
    require(sum(p.values()) == 120 and not (p - full), "Pressure report mismatch")
    require(sum(full.values()) == 160 and len({key[0] for key in full}) == 159,
            "Unexpected axiom report count")
    print("Source and axiom cross-check OK. 43 targets + 4 dependencies, 160 reports, 159 names.")
    return src, p, full


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--files-only", action="store_true", help="No compiler needed")
    group.add_argument("--modules", action="store_true", help="Compile the 47 separate source modules")
    args = parser.parse_args()
    src, pressure_log, full_log = check_files()
    if args.files_only:
        return
    lean = shutil.which("lean")
    require(lean, "Lean was not found. Run via lake env in the Mathlib 4.8.0 project.")
    version = subprocess.check_output([lean, "--version"]).decode().strip()
    print(version, flush=True)
    require("version 4.8.0," in version, "This archive uses Lean 4.8.0.")
    if args.modules:
        queue = [(MODULES / name, True, reports(info["log"])) for name, info in src.items()]
    else:
        queue = [(HERE / (PRESSURE + ".lean"), True, pressure_log),
                 (HERE / (CRITICAL + ".lean"), False, full_log - pressure_log)]
    fresh = Counter()
    with tempfile.TemporaryDirectory(prefix="ising-final-") as root:
        path = Path(root)
        lookup = [root] + [str(Path(d).resolve()) for d in
                           os.environ.get("LEAN_PATH", "").split(os.pathsep) if d]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(lookup))
        for source, emit, expected in queue:
            shutil.copyfile(source, path / source.name)
            output = ["-o", source.stem + ".olean"] if emit else []
            cmd = [lean, "-j", "1", "-s", "4096", *output, source.name]
            result = subprocess.run(cmd, cwd=path, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            log = result.stdout.decode("utf8", "replace").replace("\r\n", "\n")
            if result.returncode or re.search(r"error:|warning:", log):
                print(log)
                raise SystemExit("Lean error or warning: " + source.name)
            checked = reports(log)
            require(checked == expected, "Axiom lists differ: " + source.name)
            fresh.update(checked)
            print(source.name, "OK", sum(checked.values()), "reports", flush=True)
            if not args.modules:
                theorem = "exactSolution" if source.stem == PRESSURE else "criticalRecovery"
                print(log[log.index("Audit228." + theorem + " ("):], flush=True)
    require(fresh == full_log, "Fresh compilation did not cover the full archive")
    print("PASS. All 160 axiom reports match the archive.")


if __name__ == "__main__":
    run()
