"""Write linear-combination certificates from the independently saved physical box terms."""
import json
from pathlib import Path
import sympy as sp
import Split136

root=Path(__file__).resolve().parent


def main():
    records={}
    def symbol(kind,args,work):
        name="Split136."+kind+"."+"-".join(map(str,args))+".json"
        z=sp.Symbol("v"+str(len(records)))
        if name not in records:
            records[name]=(z,int(json.loads((root/name).read_text())["value"]))
        return records[name][0]
    Split136.saved=symbol
    out=["import Mathlib.Tactic.NormNum","namespace Split136Audit"]
    report={}
    total=[]
    for i,j,k,mult in [(2,6,6,3),(6,4,4,3),(4,5,5,3),(3,5,6,6)]:
        name="".join(map(str,sorted([i,j,k])))
        components=Split136.solve(i,j) if j==k else Split136.distinct(i,j,k)
        values=[]
        sums=[]
        for ix,component in enumerate(components):
            expr=sp.expand(component)
            items=[]
            for key,(sym,v) in records.items():
                if expr.coeff(sym):
                    items.append((key,int(expr.coeff(sym)),v))
            value=sum(c*v for key,c,v in items)
            sums.append(value)
            report.setdefault(name,[]).append({"value":value,"terms":items})
            terms=" + ".join(f"({c})*({v})" for key,c,v in items)
            values.append(str(value))
            out.extend([f"theorem component{name}_{ix} : ({terms} : ℤ) = ({value}) := by norm_num",
                        f"#print axioms component{name}_{ix}"])
        x=sum(sums)
        out.extend([f"theorem coefficient{name} : ("+" + ".join(f"({c})" for c in values)+f" : ℤ) = {x} := by norm_num",
                    f"#print axioms coefficient{name}"])
        total.append((mult,x))
    weighted=sum(c*v for c,v in total)
    out.extend(["theorem diagonal14 : ("+" + ".join(f"{c}*{v}" for c,v in total)+f" : ℤ) = {weighted} := by norm_num",
                "#print axioms diagonal14","end Split136Audit"])
    report["directional_orbit_sum"]=weighted
    (root/"Split136Audit.lean").write_text("\n".join(out)+"\n",encoding="utf8")
    (root/"Split136Audit.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print(total,weighted)

if __name__=="__main__":
    main()
