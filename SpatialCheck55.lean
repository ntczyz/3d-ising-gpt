import Spatial55
import Pair32
namespace SpatialCheck55
open Pair32
def p := 1009
def rot (t a : Nat) := a/2+(a%2)*2^(t-1)
def mirror (t a : Nat) := (idx t).foldl (fun v i => 2*v+(a/2^i)%2) 0
def key (t a : Nat) :=
  ((idx t).foldl (fun (v : Nat × Nat × Nat) _ => (rot t v.1,rot t v.2.1,
        min v.2.2 (min v.1 v.2.1))) (a,mirror t a,2^t)).2.2
def bit (a j : Nat) := (a/2^j)%2
def leaf (t a b : Nat) := Id.run do
  let mut v := (1,0,0,1)
  for j in idx t do
    let w := 757^(2-bit a j-bit b j)%p
    let (A,B,C,D) := v
    v := ((A+B*w*505)%p,(A*505+B*w)%p,(C+D*w*505)%p,(C*505+D*w)%p)
  return ((v.1+v.2.2.2)^2)%p
def matrix (t : Nat) : Mat := Id.run do
  let st := idx (2^t)
  let keys := tab (2^t) (key t)
  let reps := st.filter (fun s => keys[s]! == s)
  let gr := reps.map (fun a => st.filter (fun s => keys[s]! == a))
  return (reps.map (fun a =>
    let W := (757^(2*(idx t).countP a.testBit)*505^((idx t).countP (a ^^^ rot t a).testBit))%p
    (gr.map (fun g => W*(g.foldl (fun z b => z+leaf t a b) 0)%p)).toArray)).toArray
def det (matrix : Mat) : Nat := Id.run do
  let n := matrix.size
  let mut m := matrix
  let mut d := 1
  for i in idx n do
    let some j := (idx n).find? (fun j => j>=i && ((m.get! j).get! i) != 0) | return 0
    if j != i then
      let u := m[i]!
      m := (m.set! i m[j]!).set! j u
      d := neg p d
    let pivot := ((m.get! i).get! i)
    d := d*pivot%p
    let inv := (idx p).find? (fun k => k*pivot%p==1)
    for j in (idx n).drop (i+1) do
      let c := ((m.get! j).get! i)*(inv.getD 0)%p
      m := m.set! j (tab n (fun k => (((m.get! j).get! k)+neg p (c*((m.get! i).get! k)))%p))
  return d
def check (t : Nat) := Id.run do
  let m := matrix t
  let n := m.size
  let mut v := one n
  let mut moments := #[]
  for _ in idx (2*n) do
    v := tab n (fun i => ((idx n).foldl (fun a j => a+((m.get! i).get! j)*v[j]!) 0)%p)
    moments := moments.push v[0]!
  return (n,det (((idx n).map (fun i => tab n (fun j => moments[i+j]!))).toArray))
theorem all_depths :
    ((idx 10).map (fun i => check (i+1))) =
    [(2,912),(3,540),(4,663),(6,283),(8,701),(13,307),(18,743),(30,85),(46,124),(78,862)] := by
  native_decide
end SpatialCheck55



