from TestFold161 import check
from pathlib import Path
import json
original = json.loads(Path(__file__).with_name("TestFold161.json").read_text())
rows = []
for r in original:
    new = check(tuple(r["shape"]), True)
    for oldtest, test in zip(r["tests"], new["tests"]):
        assert test["direct"] == oldtest["direct"] and test["folded"] == oldtest["folded"]
        print(new["shape"], test["p"], [(g["children"],len(g["orders"]),g["orders"][0]) for g in test["profiles"]])
    rows.append(new)
Path(__file__).with_suffix(".json").write_text(json.dumps(rows,indent=2)+"\n")
