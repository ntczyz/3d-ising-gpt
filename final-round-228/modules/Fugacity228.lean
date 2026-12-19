import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

def den (w x : ℝ) := 1-w*x
def mom (z : I→ℝ) (n : ℕ) := (∑i,z i^n)/(Fintype.card I:ℝ)
def fug (u : ℝ) := (1-u)/(1+u)
def gas (k e : S→ℕ) (y t : ℝ) := ∑i,t^(k i)*y^(e i)

/-- The real polynomial factorization obtained by pairing Lee-Yang roots.
    This is an explicit hypothesis, not an axiom. -/
def fold (z : I→ℝ) (Q : ℝ→ℝ) : Prop :=
  ∀u, u∈Set.Icc (0:ℝ) 1 → (Q (fug u))^2*(1+u)^(2*Fintype.card I) =
    2^(2*Fintype.card I)*∏i,den (1-u^2) (z i)

def potential (z : I→ℝ) (u : ℝ) :=
  (∑i,log (den (1-u^2) (z i)))-2*(Fintype.card I:ℝ)*log (1+u)

theorem nonneg_den (x w : ℝ) (hx : x∈Set.Ico 0 1) (hw : w∈Set.Icc 0 1) :
    0<den w x := by
  exact sub_pos.mpr ((mul_le_of_le_one_left hx.1 hw.2).trans_lt hx.2)

theorem fugRange (u : ℝ) (a : u∈Set.Icc (0:ℝ) 1) : fug u∈Set.Icc (0:ℝ) 1 := by
  have g : 0<1+u := by linarith only [a.1]
  exact ⟨div_nonneg (sub_nonneg.mpr a.2) g.le,
    (div_le_one g).mpr (by linarith only [a.1])⟩

theorem fugAnti : AntitoneOn fug (Set.Icc 0 1) := by
  intro x hx y hy h
  rw [fug,fug,div_le_div_iff (by linarith only [hy.1]) (by linarith only [hx.1])]
  linarith only [h]

theorem gasMono (k e : S→ℕ) (y : ℝ) (h : 0≤y) : MonotoneOn (gas k e y) (Set.Icc 0 1) := by
  intro x hx z _ a
  exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_right
    (pow_le_pow_left hx.1 a (k i)) (pow_nonneg h (e i))

theorem logFold (z : I→ℝ) (Q : ℝ→ℝ) (ez : ∀i,z i∈Set.Ico 0 1) (f : fold z Q)
    (pq : ∀t,t∈Set.Icc (0:ℝ) 1 → 0<Q t) (u : ℝ) (hu : u∈Set.Icc 0 1) :
    potential z u=2*log (Q (fug u))-2*Fintype.card I*log 2 := by
  have a : 0<1+u := by linarith only [hu.1]
  have b : 1-u^2∈Set.Icc (0:ℝ) 1 :=
    ⟨by nlinarith only [hu.1,hu.2],by linarith only [sq_nonneg u]⟩
  have v (i : I) (_ : i∈(univ : Finset I)) : 0<den (1-u^2) (z i) :=
    nonneg_den _ _ (ez i) b
  have h := congrArg log (f u hu)
  rw [log_mul (pow_ne_zero _ (pq _ (fugRange u hu)).ne') (pow_ne_zero _ a.ne'),
    log_mul (by positivity) (prod_pos v).ne',log_prod _ _ (fun i hi=>(v i hi).ne'),
    log_pow,log_pow,log_pow] at h
  push_cast at h
  unfold potential
  linarith only [h]

theorem antiFold (z : I→ℝ) (Q : ℝ→ℝ) (ez : ∀i,z i∈Set.Ico 0 1) (f : fold z Q)
    (pq : ∀t,t∈Set.Icc (0:ℝ) 1 → 0<Q t) (mono : MonotoneOn Q (Set.Icc 0 1)) :
    AntitoneOn (potential z) (Set.Icc 0 1) := by
  intro a ha b hb e
  rw [logFold z Q ez f pq b hb,logFold z Q ez f pq a ha]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (log_le_log (pq _ (fugRange b hb))
    (mono (fugRange b hb) (fugRange a ha) (fugAnti ha hb e))) (by norm_num)) _

#print axioms gasMono
#print axioms logFold
#print axioms antiFold

end Audit228
end
