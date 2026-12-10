"""Recompile this round and cross-check two independent calculations of the full rational functions."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import sympy as s
import Verify136 as lean


def run():
    root=Path(__file__).resolve().parent
    rc,version=lean.run([lean.compiler,"--version"],root)
    assert rc==0 and "4.8.0" in version
    modules={}
    for path in sorted(root.glob("*140.lean")):
        src=path.read_text(encoding="utf-8-sig")
        assert not re.search(r"\b(sorry|axiom|admit)\b",re.sub(r"/-[\s\S]*?-/|--[^\n]*","",src))
        rc,out=lean.run([lean.compiler,"-j","1","-o",lean.objects/(path.stem+".olean"),path.name],root)
        if rc or "sorryAx" in out or "error:" in out:
            raise ValueError(path.name+"\n"+out)
        path.with_suffix(".log").write_text(out,encoding="utf-8")
        modules[path.stem]={"sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
                            "native_decide":"Lean.ofReduceBool" in out}
        print(path.stem,flush=True)
    for name in ("DirectCap140","EightStar140","EighthBulk140","ProfilePole140"):
        subprocess.run([sys.executable,name+".py"],cwd=root,check=True,stdout=subprocess.DEVNULL)
        print(name+" arithmetic",flush=True)
    bulk=json.loads((root/"EighthBulk140.json").read_text())
    profiles=json.loads((root/"ProfilePole140.json").read_text())["bulk"]
    u=s.symbols("u")
    for h in (6,8):
        total=sum((1 if 2*i==h//2 else 2)*s.sympify(bulk[f"{i},{h//2-i}"]["function"])
                  for i in range(h//4+1))
        regrouped=sum(s.sympify(row["rational"]) for row in profiles[str(h)].values())
        assert s.cancel(total-regrouped)==0
    prior=json.loads((root/"CyclotomicJet134-order6.json").read_text())["rows"]
    count=0
    for row in prior:
        key=f"{row['j']},{row['k']}"
        if key in bulk:
            def poly(coeffs):
                return sum(c*u**i for i,c in enumerate(coeffs))
            assert s.cancel(poly(row["numerator"])/poly(row["denominator"])
                            -s.sympify(bulk[key]["function"]))==0
            count+=1
    assert count==len(bulk)==5
    tenth=0
    for row in prior:
        j,k=row["j"],row["k"]
        if j+k==5:
            num=sum(c*u**i for i,c in enumerate(row["numerator"]))
            den=sum(c*u**i for i,c in enumerate(row["denominator"]))
            tenth+=(1 if j==k else 2)*num/den
    z=s.symbols("z")
    polar=s.series(s.cancel(tenth).subs(u,z-1),z,0,0).removeO().expand()
    tenth_jets=[polar.coeff(z,-j) for j in range(5,0,-1)]
    assert tenth_jets==list(map(s.Rational,["401/16","-2005/32","4163/64","-4469/128","2589/256"]))
    result=dict(lean=version.strip(),modules=modules,programs_replayed=4,
                exact_full_rational_cross_checks=[6,8],earlier_directional_functions_matched=count,
                archived_tenth_pole_check=list(map(str,tenth_jets)))
    (root/"Checked140.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print("both complete rational functions and five independent prior directional rows agree")


if __name__=="__main__":
    run()
