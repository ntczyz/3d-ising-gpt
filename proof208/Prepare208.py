"""Re-use round 201's pinned, missing-only compiler for round 136 imports."""
from pathlib import Path

program = Path(__file__).resolve().parents[1] / "proof201" / "Prepare201.py"
source = program.read_text(encoding="utf8")
old = "for m in imports(root/'GibbsCap28.lean'):scan(m)"
assert source.count(old) == 1
source = source.replace(old, """for file in ["TraceThree136.lean", "TraceDigits136.lean"]:
    for m in imports(root/file):scan(m)""")
source = source.replace("ising201-dependencies", "ising208-dependencies")
exec(compile(source, str(program), "exec"), {"__file__": str(program)})
