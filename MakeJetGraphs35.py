"""Serialize column graphs as Lean data; the polynomial proof evaluates this data exactly."""
from pathlib import Path
from LocalFeedback35 import families,build
def generate():
    data=["namespace JetGraphs35","abbrev Edge := Nat × Nat × Int",
          "structure Graph where","  rows : Array (List Edge)","  accepting : Nat","  factor : Int","  deriving Inhabited"]
    names=[]
    for num,(c,a,b) in enumerate(families()):
        rows,end=build(a,b)
        name=f"graph{num}"
        names.append(name)
        data.append(f"def {name} : Graph := ⟨#[")
        data.append(",\n".join("  ["+",".join(f"({j},{h},{n})" for j,h,n in row)+"]" for row in rows))
        data.append(f"],{end},{c}⟩")
    data+=["def graphs : List Graph := ["+",".join(names)+"]","end JetGraphs35"]
    Path(__file__).with_name("JetGraphs35.lean").write_text("\n".join(data)+"\n",encoding="utf-8")
if __name__=="__main__": generate()
