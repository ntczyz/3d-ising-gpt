"""Audit archived Lean rounds 149–173, optionally rebuilding them in a temporary directory."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ROUNDS = range(149, 174)
NATIVE = {"Tropical149Next.lean", "Mirror150Gap.lean"}


def audit(rounds):
    sources = {}
    targets = set()
    for number in rounds:
        info = importlib.import_module(f"Audit{number}").audit()
        record = json.loads((ROOT / f"Checked{number}.json").read_bytes())
        if info["warnings"] or set(info["native"]) != NATIVE.intersection(record["sources"]):
            raise ValueError(f"Unexpected warnings or native dependencies in round {number}")
        for name, entry in record["sources"].items():
            previous = sources.setdefault(name, set(entry["deps"]))
            if previous != set(entry["deps"]):
                raise ValueError(f"Inconsistent dependencies for {name}")
        targets.update(record["targets"])
        print(f"{number} OK  targets={info['targets']}  sources={info['sources']}  "
              f"warnings={info['warnings']}  native={info['native']}", flush=True)
    print(f"Audit OK: {len(rounds)} rounds, {len(targets)} targets, "
          f"{len(sources)} distinct local Lean sources including dependencies.", flush=True)
    return sources


def compile_sources(sources):
    # Use the toolchain and Mathlib supplied by lake env, or explicit offline paths.
    lean = os.environ.get("LEAN_BIN", "lean")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    if "version 4.8.0," not in version:
        raise SystemExit(f"Expected Lean 4.8.0, got {version}")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="ising-replay-") as scratch:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [scratch, env.get("LEAN_PATH")]))
        pending = set(sources)
        while pending:
            ready = sorted(n for n in pending if not (sources[n] & pending))
            if not ready:
                raise ValueError("Cycle in local import graph")
            for name in ready:
                obj = Path(scratch) / Path(name).with_suffix(".olean").name
                result = subprocess.run(
                    [lean, "-j", "1", "-s", "4096", "-o", str(obj), name],
                    env=env, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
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
                        help="one or more rounds in 149–173, default all")
    parser.add_argument("--replay", action="store_true", help="also recompile via Lean 4.8.0")
    args = parser.parse_args()
    if any(n not in ROUNDS for n in args.rounds):
        parser.error("expected a round between 149 and 173")
    modules = audit(sorted(set(args.rounds)) or ROUNDS)
    if args.replay:
        compile_sources(modules)
