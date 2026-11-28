import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
namespace Width31
abbrev Col := Bool × Bool
def neqBit (a b : Bool) : Nat := if a=b then 0 else 1
def rung (a : Col) := neqBit a.1 a.2
def link (a b : Col) := neqBit a.1 b.1 + neqBit a.2 b.2
def change (s : Bool) (a : Col) : Col := (xor s a.1,xor (!s) a.2)
def stagger (s : Bool) : List Col → List Col
  | [] => []
  | a::l => change s a :: stagger (!s) l
def rest (a : Col) : List Col → Nat
  | [] => 0
  | b::l => link a b+rung b+rest b l
def horiz : List Col → Nat
  | [] => 0
  | a::l => rung a+rest a l
theorem rung_swap (s : Bool) (a : Col) : rung a + rung (change s a) = 1 := by
  obtain ⟨a,b⟩ := a; cases s <;> cases a <;> cases b <;> decide
theorem link_swap (s : Bool) (a b : Col) :
    link a b + link (change s a) (change (!s) b) = 2 := by
  obtain ⟨v,u⟩ := a; obtain ⟨c,d⟩ := b
  cases s <;> cases v <;> cases u <;> cases c <;> cases d <;> decide
theorem rest_complement (s : Bool) (a : Col) (cs : List Col) :
    rest a cs + rest (change s a) (stagger (!s) cs) = 3*cs.length := by
  induction cs generalizing s a with
  | nil => rfl
  | cons b bs ih =>
    simp only [rest,stagger,List.length_cons]
    have t := ih (!s) b
    have u := rung_swap (!s) b
    have v := link_swap s a b
    omega
theorem horizontal_complement (s : Bool) (a : Col) (cs : List Col) :
    horiz (a::cs) + horiz (stagger s (a::cs)) = 3*cs.length+1 := by
  simp only [horiz,stagger]
  have t := rest_complement s a cs
  have u := rung_swap s a
  omega
-- Exact generation of all physical mismatch exponents by appending one column at the start.
def kernelExp : List (Col × Col) → Nat
  | [] => 0
  | (a,b)::l => rung a+link a b+(match l with | [] => 0 | (c,_)::_ => link a c)+kernelExp l
def verticalExp (l : List (Col × Col)) := (l.map (fun p => link p.1 p.2)).sum
theorem physical_exponent (l : List (Col × Col)) :
    kernelExp l = horiz (l.map Prod.fst) + verticalExp l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    cases l with
    | nil => simp [kernelExp,horiz,rest,verticalExp]
    | cons p l =>
      rcases p with ⟨c,d⟩
      simp only [List.map_cons,Prod.fst, horiz] at ih ⊢
      rw [kernelExp,rest]
      unfold verticalExp at ih ⊢
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      omega
def spin (q : ℝ) (a b : Bool) := if a=b then 1 else q
def sign (a : Bool) : ℝ := if a then -1 else 1
def delta (a b : Bool) : ℝ := if a=b then 1 else 0
theorem signed_kernel (q : ℝ) (a b : Bool) :
    spin q a false * spin q false b - spin q a true * spin q true b =
    sign a * (1-q^2) * delta a b := by
  cases a <;> cases b <;> simp [spin,sign,delta] <;> ring
-- Tensorization of the entire signed longitudinal convolution in any bit length.
def contract (q : ℝ) : List (Bool × Bool) → ℝ
  | [] => 1
  | (a,b)::l => spin q a false * spin q false b * contract q l -
      spin q a true * spin q true b * contract q l
def phaseDelta : List (Bool × Bool) → ℝ
  | [] => 1
  | (a,b)::l => sign a*delta a b*phaseDelta l
theorem vertical_inverse (q : ℝ) (l : List (Bool × Bool)) :
    contract q l=(1-q^2)^l.length*phaseDelta l := by
  induction l with
  | nil => simp [contract,phaseDelta]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    simp only [contract,phaseDelta,List.length_cons,← sub_mul, signed_kernel,ih,pow_succ]
    ring
-- Normalized symmetric transfer is H V H, with H the half horizontal weight.
theorem reciprocal {G : Type*} [Group G] (j h v : G)
    (hh : j*h*j⁻¹=h⁻¹) (hv : j*v*j⁻¹=v⁻¹) :
    j*(h*v*h)*j⁻¹=(h*v*h)⁻¹ := by
  calc
    _ = (j*h*j⁻¹)*(j*v*j⁻¹)*(j*h*j⁻¹) := by group
    _ = _ := by rw [hh,hv]; group
end Width31


