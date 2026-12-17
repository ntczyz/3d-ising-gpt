import Energy225
import Cost225
import Sharp215
import Condition215
set_option autoImplicit false
namespace Certificate225
open Boundary214 Pinned215 Finset
noncomputable section

theorem pair_average {I : Type*} (E : Finset I) (p x y : I→ℝ)
    (norm : ∑ i∈E,p i=1) (pos : 0≤avg E p y) (eq : avg E p x=avg E p y) :
    avg E p (fun i=>x i*y i)=bond (avg E p y) (plus E p x y) := by
  have t := condition E p x y norm pos
  unfold cov at t
  rw [eq] at t
  unfold bond
  linarith only [t]

structure Pair where
  u : ℕ→ℝ
  v : ℕ→ℝ
  M : ℝ→ℝ
  N : ℝ→ℝ
  um : realises u M
  vn : realises v N
  m : ∀ r : ℝ, 0 < r → r < 1 → 0 ≤ M r ∧ M r ≤ 1
  n : ∀ r : ℝ, 0 < r → r < 1 → 0 ≤ N r ∧ N r ≤ 1

def energy (X : Pair) (r : ℝ) := bond (X.M r) (X.N r)
def sample (u v : ℕ→ℝ) (n : ℕ) (r : ℝ) :=
  bond (lower (r^n) (window u n r)) (lower (r^n) (window v n r))

theorem edgeWindows (X : Pair) (n : ℕ) (r : ℝ) (p : 0<r) (t : r<1) :
    -2*width (r^n)≤sample X.u X.v n r-energy X r ∧
    sample X.u X.v n r-energy X r≤width (r^n) := by
  have g := pow_nonneg p.le n
  have m := sharp _ _ X.um r p t n
  have v := sharp _ _ X.vn r p t n
  have l := X.m r p t
  have h := X.n r p t
  exact bond_error _ _ _ _ _ (approx _ _ _ g l.2 m) (approx _ _ _ g h.2 v)
    (rangeLow _ _ _ g l.1 l.2 m) h

def certificate (u v s t : ℕ→ℝ) (n : ℕ) (r θ : ℝ) :=
  sample u v n r - sample s t n r + 3*width (r^n) + cost r θ

theorem zeroRemoved (X Y : Pair) (n : ℕ) (r θ E : ℝ)
    (p : 0<r) (t : r<1) (x : energy Y r-cost r θ≤E) :
    energy X r-E≤certificate X.u X.v Y.u Y.v n r θ :=
  fieldRebate _ _ _ _ _ _ _ x (edgeWindows X n r p t).1 (edgeWindows Y n r p t).2

#print axioms pair_average
#print axioms edgeWindows
#print axioms zeroRemoved
end
end Certificate225
