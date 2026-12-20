"""Read-only integrity and provenance checks for the NERV-WMY audit.

Python 3.10+ standard library. No downloads, extraction, compilation or unpickling.
Use --source GROUP PATH to compare Lean files in a separate source checkout or
a GitHub source ZIP at the revision in checks.json. See Reproduce.md for Lean.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import re
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
UPSTREAM = ("zero", "field", "partition", "critical")
GROUPS = UPSTREAM + ("columns", "energy", "abf", "center", "isotherm")
REPORTS = {
    "zero": "release431/verified.json",
    "field": "rel-field/check431/verified.json",
    "partition": "rel-partition/check431/verified.json",
}
CORE = "rel-critical/checked/"
EXAMPLES = {
    "zero": ("Cubic.pressure_formula", "Cubic.two_angle_limit", "Cubic.free_limit"),
    "field": ("Cubic.field_pressure_formula", "Cubic.field_pressure_limit"),
    "partition": ("Cubic.spinSum_eq_expanded", "Cubic.spinSum_eq_grid"),
    "critical": ("Cubic.beta_exists", "Cubic.delta_criterion"),
    "isotherm": ("Rev229.actualIsotherm", "Rev229.actualReadout", "Rev229.actualResidual"),
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest(data):
    values = {}
    for row in data.decode("utf-8").splitlines():
        if not row:
            continue
        h, name = row.split("  ", 1)
        check(re.fullmatch("[0-9a-f]{64}", h), "bad digest for " + name)
        check(name not in values and not PurePosixPath(name).is_absolute()
              and ".." not in PurePosixPath(name).parts and "\\" not in name,
              "duplicate or unsafe path " + name)
        values[name] = h
    return values


def check_checkout(key, path, hashes):
    check(key in hashes, "unknown source group " + key)
    expected = hashes[key]
    if path.is_dir():
        for name, h in expected.items():
            check(digest((path / name).read_bytes()) == h, "source mismatch " + name)
    else:
        with zipfile.ZipFile(path) as z:
            roots = {n[:-len("Cubic.lean")] for n in z.namelist()
                     if n == "Cubic.lean" or n.endswith("/Cubic.lean")}
            roots = {p for p in roots if all(p + n in z.NameToInfo for n in expected)}
            check(len(roots) == 1, "cannot identify a unique source root")
            prefix = roots.pop()
            for name, h in expected.items():
                check(digest(z.read(prefix + name)) == h, "source mismatch " + name)
    print(f"  {key}: {len(expected)} pinned Lean source files match")


def check_group(z, key, group):
    def read(suffix):
        return (HERE / "evidence" / (key + suffix)).read_bytes()
    rec, log = json.loads(read(".json")), read(".log")
    check(rec["rc"] == 0 and rec["log_sha256"] == digest(log), key + " receipt")
    command = rec["command"]
    check(command[1] == "check" and command[3].endswith("Roots.txt"), key + " arguments")
    check(z.read(CORE + "split/" + command[3]) == read(".txt"), key + " root input")
    roots = read(".txt").decode().splitlines()
    count, steps = group["roots"], group["reachable"]
    check(len(roots) == len(set(roots)) == count and all(roots), key + " root count")
    check(set(EXAMPLES.get(key, ())).issubset(roots), key + " missing theorem")
    lines = log.decode().splitlines()
    check(f"Checking {count} roots using {steps} reachable declarations from an empty kernel"
          in lines, key + " dependency count")
    check(lines[-1] == f"All {count} selected roots replayed and matched.", key + " replay")
    check({s[15:] for s in lines if s.startswith("standard axiom ")} == ALLOWED, key + " axioms")
    if key in REPORTS:
        data = json.loads(z.read(REPORTS[key]))
        check(len(data["modules"]) == group["modules"], key + " module count")
        check(all(step["code"] == 0 for step in data["steps"]), key + " compilation")
        check(set(data["axioms"]) == set(roots), key + " axiom reports")
        check(all(set(xs) <= ALLOWED for xs in data["axioms"].values()), key + " axiom list")
    if key == "critical":
        mods = z.read(CORE + "split/Native170.txt").decode().splitlines()
        check(sum("CubicArchive/" not in m for m in mods) == group["modules"]
              and len(mods) - group["modules"] == 37, "critical module count")
    if key == "isotherm":
        bridge = json.loads(z.read("Bridge229.json"))
        check(len(bridge["reports"]) == 43 and len(bridge["applications"]) == 5,
              "supporting modules and final applications")
        expected = []
        for report in bridge["reports"]:
            name, h = report["module"], report["source"]
            check(digest(z.read(name + ".lean")) == h, name + " hash")
            data = z.read(f"rev229-variants/{name}-{h[:9]}.log")
            check(digest(data) == report["log"], name + " compilation receipt")
            expected += report["roots"]
        check(expected + bridge["applications"] == roots, "isotherm roots")
        source = z.read("CriticalField229.lean")
        check(digest(source) == bridge["join_sha256"], "application source")
        terms = [s.removeprefix("theorem ") for s in source.decode().splitlines()
                 if s.startswith("theorem ")]
        actual = (HERE / "evidence/IsoApps.log").read_text(encoding="utf-8").splitlines()
        check(len(terms) == 5 and terms == [s.replace("Rev229.", "") for s in actual],
              "five application terms")
    print(f"  {key:10} {count:3} selected roots   {steps:7,} reachable declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", nargs=2, action="append", default=[], metavar=("GROUP", "PATH"))
    args = parser.parse_args()
    public = manifest((HERE / "SHA256SUMS").read_bytes())
    for name, h in public.items():
        check(digest((HERE / name).read_bytes()) == h, "public file mismatch " + name)
    index = json.loads((HERE / "checks.json").read_bytes())
    check(set(GROUPS) == set(index["groups"]), "group coverage")
    check(set(index["material"]) == {g["archive"] for g in index["groups"].values()},
          "package coverage")
    print(f"SHA-256 matches for {len(public)} public files.")
    hashes = {}
    for name, info in index["material"].items():
        check(public["packages/" + name] == info["sha256"], name + " package digest")
        with zipfile.ZipFile(HERE / "packages" / name) as z:
            members = set(z.namelist())
            check(len(members) == len(z.namelist()) == info["members"], name + " ZIP entries")
            mf = "DIGESTS.txt" if "DIGESTS.txt" in members else "SHA256SUMS"
            items = manifest(z.read(mf))
            check(set(items) == members - {mf}, name + " internal file list")
            for member, h in items.items():
                check(digest(z.read(member)) == h, name + "/" + member)
            for local, (src, archived) in index["sources"].items():
                if src == name:
                    check(public[local] == items[archived], local + " differs from ZIP")
            if name == "upstream.zip":
                refs = json.loads(z.read("ReleaseReview.json"))["repos"]
                related = json.loads(z.read("related-material.json"))
                for key in UPSTREAM:
                    row = index["groups"][key]
                    check(refs[row["repository"]]["sha"] == row["commit"], key + " pin")
                    if key in REPORTS:
                        records = json.loads(z.read(REPORTS[key]))["src_sha256"]
                    else:
                        records = related[key]["lean"]
                    table = {f: h for f, h in records.items() if f.endswith(".lean")}
                    if key == "critical":
                        tools = {"proof/" + f + ".lean" for f in
                                 ("Cache", "Extend", "Reader", "Rebuild", "Shape")}
                        paths = z.read(CORE + "split/Native170.txt").decode().splitlines()
                        native = {m.removeprefix("../lib/").removesuffix(".olean") + ".lean"
                                  for m in paths if "CubicArchive/" not in m}
                        check(native | tools == set(table) and not (native & tools),
                              "critical source and proof helper inventory")
                    else:
                        check(len(table) == row["modules"], key + " upstream sources")
                    hashes[key] = table
                cross = json.loads(z.read("crosscheck.json"))
                check(cross["delta"] == ["lean-toolchain"] and cross["lean"] == 8852,
                      "Mathlib comparison record")
            for key in GROUPS:
                group = index["groups"][key]
                if group["archive"] == name:
                    check_group(z, key, group)
    for key, path in args.source:
        check_checkout(key, Path(path), hashes)
    print("PASS. This checked files and recorded results only. Lean was not run.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, IndexError, zipfile.BadZipFile) as e:
        sys.exit(f"FAIL. {e}")
