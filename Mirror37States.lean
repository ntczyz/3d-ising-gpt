import Mirror37Reach
namespace Mirror37States

def edges (h w : Nat) : List (Nat × Nat) :=
  ((List.range h).bind fun r => (List.range (w-1)).map fun c => (r*w+c,r*w+c+1)) ++
  ((List.range (h-1)).bind fun r => (List.range w).map fun c => (r*w+c,(r+1)*w+c))
def reachable (h w : Nat) : Nat := Id.run do
  let bound:=3^(h*w)
  let mut seen:=Array.mkArray bound false
  let mut queue:=#[0]
  seen:=seen.set! 0 true
  let bonds:=(edges h w).map fun (i,j) => (3^i,3^j)
  for k in [:bound] do
    if k≥queue.size then break
    let s:=queue[k]!
    for (u,v) in bonds do
      let a:=s/u%3
      let b:=s/v%3
      let rest:=s-a*u-b*v
      let next:List Nat:= if a=0 && b=0 then [s+u+v,s+2*(u+v)] else
        if a=b then [rest] else if a=0 || b=0 then [rest+b*u+a*v] else []
      for t in next do
        if !seen[t]! then
          seen:=seen.set! t true
          queue:=queue.push t
  return queue.size

theorem finite_reach : reachable 3 2=183 ∧ reachable 3 3=4921 ∧ reachable 3 4=132859 := by native_decide
end Mirror37States
