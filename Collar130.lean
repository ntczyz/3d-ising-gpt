import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pi
namespace Collar130
open scoped BigOperators
variable {V E : Type} [Fintype V] [DecidableEq V]
abbrev Spins (V : Type) := V → Bool
def sw (inside : V → Bool) (color : Bool) (q s : Spins V) : Spins V :=
  fun v => xor (inside v && xor (q v) color) (s v)

def partner (q s : Spins V) : Spins V := fun v => xor (q v) (s v)
def cut (a b : Bool) : Nat := if a=b then 0 else 1
def src (a b : Bool) : ℤ := if a=b then 1 else -1
def cost (a b p r : Bool) := cut a b+cut (xor p a) (xor r b)

theorem edge_cost (a b p r i j c : Bool) (collar : i ≠ j → (p=c ∨ r=c)) :
    cost (xor (i && xor p c) a) (xor (j && xor r c) b) p r = cost a b p r := by
  revert a b p r i j c; decide

def costAll (edges : List (V × V)) (q s : Spins V) :=
  (edges.map fun (a,b) => cost (s a) (s b) (q a) (q b)).sum

theorem preserves (I q s : Spins V) (c : Bool) (edges : List (V × V))
    (sep : ∀ e ∈ edges, I e.1 ≠ I e.2 → q e.1=c ∨ q e.2=c) :
    costAll edges q (sw I c q s) = costAll edges q s := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [costAll,List.map_cons,List.sum_cons] at *
    exact congrArg₂ (·+·) (edge_cost _ _ _ _ _ _ _ (sep e (by simp))) (ih (fun f hf => sep f (by simp [hf])))

def relabel (I q : Spins V) (c : Bool) : Spins V ≃ Spins V where
  toFun := sw I c q
  invFun := sw I c q
  left_inv s := by funext v; simp only [sw]; cases I v <;> cases q v <;> cases c <;> cases s v <;> rfl
  right_inv s := by funext v; simp only [sw]; cases I v <;> cases q v <;> cases c <;> cases s v <;> rfl

def diff (q s : Spins V) (i j : V) :=
  src (s i) (s j) - src (partner q s i) (partner q s j)

theorem sign_swap (I q s : Spins V) (c : Bool) (i j : V) (hi : I i=true) (hj : I j=true) :
    diff q (sw I c q s) i j = -diff q s i j := by
  simp only [diff,sw,partner,hi,hj]
  cases q i <;> cases q j <;> cases s i <;> cases s j <;> cases c <;> decide

-- B can include pins or an arbitrary weight depending on the exterior.
theorem cancellation (I q : Spins V) (c : Bool) (i j : V) (hi : I i=true) (hj : I j=true)
    (edges : List (V × V)) (sep : ∀ e ∈ edges, I e.1 ≠ I e.2 → q e.1=c ∨ q e.2=c)
    (B : Spins V → ℤ) (out : ∀ s, B (sw I c q s)=B s) (k : Nat) :
    (∑ s : Spins V, if costAll edges q s=k then B s*diff q s i j else 0)=0 := by
  let term := fun s : Spins V => if costAll edges q s=k then B s*diff q s i j else 0
  have h : ∑ s, term s = -∑ s,term s := by
    rw [←Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (relabel I q c)
    intro s
    change term s = -(term (sw I c q s))
    simp only [term,preserves _ _ _ _ _ sep,sign_swap _ _ _ _ _ _ hi hj,out]
    split <;> ring
  change (∑ s,term s)=0
  omega

-- Once an edge on a cubic shell is bad, each of its two adjacent squares
-- has another bad edge; their two sets of three alternate edges are disjoint.
theorem square_detours (s t a b c d : Bool) (h : s ≠ t) :
    3 ≤ cut s t + (cut s a + cut a b + cut b t) + (cut s c + cut c d + cut d t) := by
  revert s t a b c d; decide
theorem pair_pays (s t p r : Bool) : cut p r ≤ cost s t p r := by
  cases s <;> cases t <;> cases p <;> cases r <;> decide
end Collar130


