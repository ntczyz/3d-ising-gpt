#!/usr/bin/env python3
"""Portable, zero-local-dependency verifier & auditor for Ising Round 148 + bridge modules.

Works on any Linux, macOS, or Windows terminal (both inside the full `3d-ising-gpt` archive
and in a standalone Round-148 bundle) with either:
  1. Standard Lean 4 + Lake (`lake exe cache get && python verify_all.py`), OR
  2. Explicit environment variables `LEAN_BIN` and `LEAN_PATH` (for offline Mathlib caches), OR
  3. Offline audit mode (`python verify_all.py --audit-only`) using Python stdlib only.

Zero hardcoded machine paths. Pure Python standard library.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent

# Explicit 31-module Round-148 + pure-kernel bridge manifest (24 original + 5 bridges + 2 roots).
ROUND148_ALL_MODULES = [
    "BinaryBand148.lean",
    "BoundaryJet148.lean",
    "ConeProduct148.lean",
    "CylinderLimit148.lean",
    "Diagonal148.lean",
    "DiffTransform148.lean",
    "Excursion148.lean",
    "Excursion148Table.lean",
    "GridTransfer148.lean",
    "Growth148.lean",
    "InverseLimit148.lean",
    "Ising148All.lean",
    "Ising148Pure.lean",
    "Isotropic148.lean",
    "KernelJet148.lean",
    "LocalBond147.lean",
    "Minimal148.lean",
    "Momentum148.lean",
    "Momentum148Loops.lean",
    "MovingPole148.lean",
    "NoEquation148.lean",
    "Orders148.lean",
    "PairMemory148.lean",
    "RibFill148.lean",
    "SampleWeak148.lean",
    "ScalarCone148.lean",
    "StarLeak148.lean",
    "ThermoTail148.lean",
    "Tile148.lean",
    "Witness148.lean",
    "WitnessPoly148.lean",
]

# The 5 finite-enumeration modules permitted to use `native_decide` (`Lean.ofReduceBool`).
ALLOWED_NATIVE = {
    "LocalBond147.lean",
    "StarLeak148.lean",
    "Orders148.lean",
    "Excursion148Table.lean",
    "Momentum148Loops.lean",
}

# Pure-kernel modules that must compile with ZERO warnings and ZERO `Lean.ofReduceBool`.
PURE_BRIDGE_MODULES = {
    "SampleWeak148.lean",
    "WitnessPoly148.lean",
    "CylinderLimit148.lean",
    "GridTransfer148.lean",
    "DiffTransform148.lean",
}

PORTABLE_PYTHON_CHECKS = [
    "ConeCheck148.py",
    "LoopCone148.py",
    "EnergyAudit148.py",
    "Excursion148.py",
    "Momentum148Loops.py",
    "Orders148.py",
    "Orders148Rational.py",
]

PURE_KEY_THEOREMS = [
    "'NoEquation148.separation' depends on axioms: [propext, Quot.sound, Classical.choice]",
    "'SampleWeak148.separation_auto_samples' depends on axioms: [propext, Quot.sound, Classical.choice]",
    "'WitnessPoly148.separation_mvpoly' depends on axioms: [propext, Quot.sound, Classical.choice]",
    "'CylinderLimit148.aligned_cov_limit' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'GridTransfer148.D_conj_pauli' depends on axioms: [propext, Quot.sound, Classical.choice]",
    "'DiffTransform148.no_complex_ode_samples' depends on axioms: [propext, Classical.choice, Quot.sound]",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments(text: str) -> str:
    return re.sub(r"/-[\s\S]*?-/|--[^\n]*", "", text)


def local_imports(path: Path) -> list[Path]:
    plain = strip_comments(path.read_text(encoding="utf-8-sig"))
    deps: list[Path] = []
    for mod in re.findall(r"^import\s+([\w.]+)", plain, re.M):
        cand = ROOT / (mod + ".lean")
        if cand.exists():
            deps.append(cand)
    return deps


def resolve_check_script(name: str) -> Path | None:
    for cand in (ROOT / "checks" / name, ROOT / name):
        if cand.exists():
            return cand
    return None


def discover_lean(args: argparse.Namespace) -> tuple[list[str], dict[str, str], Path]:
    """Return (lean_cmd_prefix, env, build_lib_dir) without any hardcoded machine paths."""
    build_dir = Path(args.build_dir or os.environ.get("ISING_BUILD_DIR", str(ROOT / "build" / "lib"))).resolve()
    build_dir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)

    lean_bin = args.lean_bin or os.environ.get("LEAN_BIN")
    if lean_bin:
        cmd_prefix = [lean_bin]
        extra_paths = [str(build_dir)]
        if args.lean_path:
            extra_paths.append(args.lean_path)
        elif os.environ.get("LEAN_PATH"):
            extra_paths.append(os.environ["LEAN_PATH"])
        env["LEAN_PATH"] = os.pathsep.join(extra_paths)
        return cmd_prefix, env, build_dir

    lake = shutil.which("lake")
    if lake and (ROOT / "lakefile.lean").exists():
        probe = subprocess.run(
            [lake, "env", "python3" if shutil.which("python3") else sys.executable, "-c",
             "import os, shutil; print(shutil.which('lean') or ''); print(os.environ.get('LEAN_PATH',''))"],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
        )
        if probe.returncode == 0:
            lines = probe.stdout.strip().splitlines()
            if len(lines) >= 2 and lines[0]:
                env["LEAN_PATH"] = os.pathsep.join([str(build_dir), lines[1]]) if lines[1] else str(build_dir)
                return [lines[0]], env, build_dir
        return [lake, "env", "lean"], env, build_dir

    lean_on_path = shutil.which("lean")
    if lean_on_path:
        lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = os.pathsep.join([str(build_dir), lp]) if lp else str(build_dir)
        return [lean_on_path], env, build_dir

    raise SystemExit(
        "No Lean 4.8.0 toolchain found. Install elan/lake (`lake exe cache get && python verify_all.py`) "
        "or pass `--lean-bin` / `LEAN_BIN` and `--lean-path` / `LEAN_PATH`."
    )


def run_cmd(cmd: list[str], env: dict[str, str]) -> tuple[int, str]:
    done = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")


def portability_scope() -> list[Path]:
    """Return all Round-148 portable bundle files (Lean modules, configs, audits, checks, paper)."""
    files: list[Path] = []
    for name in ROUND148_ALL_MODULES + [
        "lakefile.lean",
        "lean-toolchain",
        ".gitignore",
        "CheckedAll148.json",
        "VerifiedAll148.log",
    ]:
        p = ROOT / name
        if p.exists():
            files.append(p)
    for name in PORTABLE_PYTHON_CHECKS:
        p = resolve_check_script(name)
        if p is not None:
            files.append(p)
    paper_dir = ROOT / "paper"
    if paper_dir.exists():
        for p in sorted(paper_dir.rglob("*")):
            if p.is_file() and p.suffix in {".md", ".tex"}:
                files.append(p)
    return sorted(set(files))


def check_portability() -> dict[str, object]:
    """Verify zero hardcoded machine-specific paths exist in the Round-148 portable bundle."""
    pattern = re.compile(r"(?:(?<![A-Za-z0-9_])[A-Za-z]:[/\\]|/Users/|/home/|IsingLean480|ising147-analysis|ising136-mathlib)")
    violations: list[str] = []
    scoped = portability_scope()
    for p in scoped:
        txt = p.read_text(encoding="utf-8", errors="ignore")
        hits = pattern.findall(txt)
        if hits:
            violations.append(f"{p.relative_to(ROOT)}: {sorted(set(hits))}")
    if violations:
        raise SystemExit("Portability check FAILED:\n  " + "\n  ".join(violations))
    return {"portability": "PASS", "checked_files": len(scoped), "hardcoded_path_violations": 0}


def audit_existing() -> dict[str, object]:
    """Verify CheckedAll148.json and VerifiedAll148.log match disk sources with zero placeholders."""
    checked_path = ROOT / "CheckedAll148.json"
    log_path = ROOT / "VerifiedAll148.log"
    if not checked_path.exists() or not log_path.exists():
        raise SystemExit("Missing CheckedAll148.json or VerifiedAll148.log; run verify_all.py first.")
    report = json.loads(checked_path.read_text(encoding="utf-8"))
    log_text = log_path.read_text(encoding="utf-8").replace("\r\n", "\n")
    sources = report["sources"]
    expected_targets = sorted(ROUND148_ALL_MODULES)
    if sorted(report["targets"]) != expected_targets:
        raise SystemExit(f"Target mismatch: json={len(report['targets'])}, expected={len(expected_targets)}")
    if "4.8.0" not in report["compiler"]:
        raise SystemExit(f"Unexpected Lean compiler version: {report['compiler']}")
    native: list[str] = []
    for name, rec in sources.items():
        p = ROOT / name
        if not p.exists():
            raise SystemExit(f"Missing Lean module on disk: {name}")
        if sha256_file(p) != rec["source"]:
            raise SystemExit(f"SHA-256 mismatch for {name}")
        for dep, obj in rec.get("deps", {}).items():
            if sources[dep]["object"] != obj:
                raise SystemExit(f"Dependency object hash mismatch in {name} -> {dep}")
        plain = strip_comments(p.read_text(encoding="utf-8-sig"))
        if re.search(r"\b(sorry|admit|axiom)\b", plain):
            raise SystemExit(f"Forbidden placeholder found in {name}")
        if re.search(r"error:|sorryAx", rec["log"]):
            raise SystemExit(f"Proof error recorded in {name}")
        expected_block = f"{name} exit=0\n{rec['log']}"
        if expected_block not in log_text:
            raise SystemExit(f"Log block missing for {name}")
        if "Lean.ofReduceBool" in rec["log"]:
            if name not in ALLOWED_NATIVE:
                raise SystemExit(f"Unexpected native_decide in pure module {name}")
            native.append(name)
    for req_line in PURE_KEY_THEOREMS:
        if req_line not in log_text:
            raise SystemExit(f"Missing required pure-kernel axiom declaration: {req_line}")
    return {
        "compiler": report["compiler"],
        "modules": len(sources),
        "pure_kernel_modules": len(sources) - len(native),
        "native_decide_modules": sorted(native),
        "warnings": log_text.count("warning:"),
        "axiom_reports": sum("depends on axioms:" in line for line in log_text.splitlines()),
        "verified_log_sha256": sha256_file(log_path),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Portable Lean 4.8.0 verifier for Ising Round 148 + bridges")
    parser.add_argument("modules", nargs="*", help="Optional module stems to compile (default: all 31 Round-148+bridge modules)")
    parser.add_argument("--pure-only", action="store_true", help="Compile only the pure-kernel subset (zero native_decide)")
    parser.add_argument("--continue", dest="resume", action="store_true", help="Skip modules with unchanged hashes")
    parser.add_argument("--audit-only", action="store_true", help="Offline SHA-256 & axiom log audit only")
    parser.add_argument("--check-portability", action="store_true", help="Check Round-148 portable bundle for hardcoded local paths")
    parser.add_argument("--run-checks", action="store_true", help="Run portable Python exact-rational audits (ConeCheck/EnergyAudit/LoopCone)")
    parser.add_argument("--lean-bin", help="Explicit path to lean executable (or set LEAN_BIN)")
    parser.add_argument("--lean-path", help="Explicit LEAN_PATH for prebuilt Mathlib (or set LEAN_PATH)")
    parser.add_argument("--build-dir", help="Output directory for .olean files (default: ./build/lib)")
    args = parser.parse_args()

    if args.check_portability:
        print(json.dumps(check_portability(), indent=2))
        if not args.modules and not args.audit_only and not args.run_checks:
            return

    if args.run_checks:
        for script in ["ConeCheck148.py", "EnergyAudit148.py", "LoopCone148.py"]:
            sp = resolve_check_script(script)
            if sp is None:
                raise SystemExit(f"Missing Python check script: {script}")
            print(f"[check] running {sp.relative_to(ROOT)} ...", flush=True)
            rc = subprocess.run([sys.executable, str(sp)], cwd=sp.parent).returncode
            if rc != 0:
                raise SystemExit(f"Python check failed: {script}")
        if args.audit_only:
            res = audit_existing()
            res.update(check_portability())
            print(json.dumps(res, indent=2))
            return
        if not args.modules and not args.pure_only:
            return

    if args.audit_only:
        res = audit_existing()
        res.update(check_portability())
        print(json.dumps(res, indent=2))
        return

    cmd_prefix, env, build_dir = discover_lean(args)
    rc, ver = run_cmd(cmd_prefix + ["--version"], env)
    if rc != 0 or "4.8.0" not in ver:
        raise SystemExit(f"Expected Lean 4.8.0, got (rc={rc}): {ver}")

    checked_path = ROOT / "CheckedAll148.json"
    previous = (
        json.loads(checked_path.read_text(encoding="utf-8"))["sources"]
        if args.resume and checked_path.exists()
        else {}
    )

    if args.modules:
        targets = [ROOT / (m.removesuffix(".lean") + ".lean") for m in args.modules]
    elif args.pure_only:
        targets = [ROOT / "Ising148Pure.lean"]
    else:
        targets = [ROOT / m for m in sorted(ROUND148_ALL_MODULES)]

    verified: dict[str, dict[str, object]] = {}

    def compile_one(path: Path) -> None:
        if path.name in verified:
            return
        body = path.read_text(encoding="utf-8-sig")
        plain = strip_comments(body)
        if re.search(r"\b(sorry|admit|axiom)\b", plain):
            raise SystemExit(f"Forbidden placeholder in {path.name}")
        deps: dict[str, str] = {}
        for dep in local_imports(path):
            compile_one(dep)
            deps[dep.name] = str(verified[dep.name]["object"])
        src_hash = sha256_file(path)
        obj = build_dir / (path.stem + ".olean")
        old = previous.get(path.name, {})
        if (
            old.get("source") == src_hash
            and old.get("deps", {}) == deps
            and obj.exists()
            and old.get("object") == sha256_file(obj)
        ):
            verified[path.name] = old
            return
        rc_c, out = run_cmd(cmd_prefix + ["-j", "1", "-o", str(obj), path.name], env)
        if rc_c != 0 or "error:" in out or "sorryAx" in out:
            print(out.encode("ascii", "backslashreplace").decode())
            raise SystemExit(f"Compilation failed for {path.name}")
        if path.name in PURE_BRIDGE_MODULES and "warning:" in out:
            print(out.encode("ascii", "backslashreplace").decode())
            raise SystemExit(f"Unexpected warning in pure bridge module {path.name}")
        if "Lean.ofReduceBool" in out and path.name not in ALLOWED_NATIVE:
            raise SystemExit(f"Unexpected native_decide in pure module {path.name}")
        verified[path.name] = {
            "source": src_hash,
            "deps": deps,
            "object": sha256_file(obj),
            "log": out,
        }
        print(f"OK {path.name}", flush=True)

    for t in targets:
        compile_one(t)

    if not args.modules and not args.pure_only:
        checked_path.write_text(
            json.dumps(
                {
                    "compiler": ver.strip(),
                    "targets": [p.name for p in targets],
                    "sources": verified,
                },
                indent=2,
                ensure_ascii=False,
            ) + "\n",
            encoding="utf-8",
        )
        (ROOT / "VerifiedAll148.log").write_text(
            ver.strip() + "\n\n" + "\n".join(f"{n} exit=0\n{r['log']}" for n, r in verified.items()),
            encoding="utf-8",
        )
        summary = audit_existing()
        summary.update(check_portability())
        print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
