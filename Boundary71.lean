import Collective70

namespace Boundary71

-- Local ingredients of the duplicate-spin comparison.
theorem duplicate_energy (x y X Y J h h' : ℝ) :
    J*((x+y)*(X+Y)+(x-y)*(X-Y))+h*(x+y)+h'*(x-y) =
    2*J*(x*X+y*Y)+(h+h')*x+(h-h')*y := by ring

def oneSite (p n : ℕ) : ℤ :=
  1^p*0^n + (-1)^p*0^n + 0^p*1^n + 0^p*(-1)^n
theorem oneSite_pos (p n : ℕ) : 0 ≤ oneSite p n := by
  unfold oneSite
  have hp : (-1:ℤ)^p = 1 ∨ (-1:ℤ)^p = -1 := by
    induction p with
    | zero => simp
    | succ p ih => rcases ih with h|h <;> simp [pow_succ,h]
  have hn : (-1:ℤ)^n = 1 ∨ (-1:ℤ)^n = -1 := by
    induction n with
    | zero => simp
    | succ n ih => rcases ih with h|h <;> simp [pow_succ,h]
  rcases hp with hp|hp <;> rcases hn with hn|hn <;>
    (rw [hp,hn]; simp)
  all_goals positivity

def ss := List.range 16
def stepCost (s t : ℕ) :=
  ((Collective70.lattice 2 2).filter (fun e => t.testBit e.1 != t.testBit e.2)).length +
  ((List.range 4).filter (fun k => s.testBit k != t.testBit k)).length
def bins₁ (s : ℕ) := (List.range 9).map (fun k => (ss.filter (fun a => stepCost s a == k)).length)
def bins₂ (s : ℕ) := (List.range 17).map (fun k => (ss.map (fun a =>
  (ss.filter (fun b => stepCost s a + stepCost a b == k)).length)).sum)
theorem square_counts :
    [1,3,6].map bins₁ = [[0,1,1,3,6,3,1,1,0],[0,0,3,4,2,4,3,0,0],[0,0,2,4,5,4,0,0,1]] ∧
    [1,3,6].map bins₂ = [[0,1,0,2,5,20,28,41,62,41,28,20,5,2,0,1,0],
    [0,0,2,0,7,16,34,48,42,48,34,16,7,0,2,0,0],
    [0,0,2,0,4,12,40,56,41,48,30,8,10,4,0,0,1]] := by native_decide

def poly (q : ℝ) := q^8+4*q^7+12*q^5-5*q^4+8*q^3-2*q^2-2
def val (q : ℝ) (xs : List ℕ) := xs.foldr (fun k v => k+q*v) 0
theorem switch (q : ℝ) :
    val q [0,0,2,0,4,12,40,56,41,48,30,8,10,4,0,0,1]*val q [0,0,3,4,2,4,3,0,0] -
    val q [0,0,2,0,7,16,34,48,42,48,34,16,7,0,2,0,0]*val q [0,0,2,4,5,4,0,0,1] =
    -q^4*(1-q^2)^5*poly q := by norm_num [val,poly,List.foldr]; ring
theorem one_vs_stripe (q : ℝ) :
    val q [0,1,0,2,5,20,28,41,62,41,28,20,5,2,0,1,0]*val q [0,0,3,4,2,4,3,0,0] -
    val q [0,0,2,0,7,16,34,48,42,48,34,16,7,0,2,0,0]*val q [0,1,1,3,6,3,1,1,0] =
    q^3*(1-q^2)^6*(1+q^2)*(1+2*q+2*q^3+q^4) := by norm_num [val,List.foldr]; ring
theorem change_variable (x : ℝ) (h : 0 < x) :
    (1+x)^8*poly (x/(1+x)) =
    16*x^8+32*x^7-80*x^5-135*x^4-116*x^3-58*x^2-16*x-2 := by
  unfold poly
  field_simp [show 1+x≠0 by linarith]; ring
theorem bracket : poly (6446893/10000000)<0 ∧ 0<poly (6446894/10000000) := by norm_num [poly]

-- No assumed extremal principle needed for these numerical certificates:
-- all row ratios are explicitly compared against the all-plus one.
def cert (r c n lo hi : ℕ) := Id.run do
  let N := r*c
  let S := List.range (2^N)
  let es := Collective70.lattice r c
  let ws : Array Nat := (S.map (fun s =>
    let k := (es.filter (fun e => s.testBit e.1 != s.testBit e.2)).length
    9^k*14^(es.length-k))).toArray
  let den := ws.toList.sum*23^N
  let mut v := Array.mkArray S.length 1
  let mut w := v
  for _ in List.range n do
    v := w
    w := (S.map (fun s => ws.get! s * v.get! s)).toArray
    for j in List.range N do
      let old := w
      w := (S.map (fun s => 28*old.get! s + 18*old.get! (s ^^^ 2^j))).toArray
  let avg := fun (a : Array Nat) => (S.map (fun s => ws.get! s*a.get! s)).sum
  return (S.all (fun s => w.get! s * v.get! 0 ≤ w.get! 0 * v.get! s)) &&
    lo*den*avg v < 10^15*avg w && 10^15*w.get! 0 < hi*den*v.get! 0

theorem tube_3x4 : cert 3 4 20 1058341834340645 1058341834340646 = true := by native_decide
theorem tube_4x4 : cert 4 4 12 1086794776034478 1086794780450871 = true := by native_decide
end Boundary71
