import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PlaneVariance134
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Spin (V : Type*) := V → Bool

def char (s : Spin V) (p : Finset V) : ℝ :=
  ∏ v, if v ∈ p then (if s v then (1:ℝ) else -1) else 1

theorem char_mul (s : Spin V) (p r : Finset V) :
    char s p * char s r = char s ((p \ r) ∪ (r \ p)) := by
  unfold char
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  by_cases hp : v ∈ p <;> by_cases hr : v ∈ r <;> cases hs : s v <;> simp [hp, hr, hs]

def mean (w f : Spin V → ℝ) := ∑ s, w s * f s

private theorem mean_sum {I : Type*} (w : Spin V → ℝ) (l : Finset I) (f : I → Spin V → ℝ) :
    mean w (fun s => ∑ i ∈ l, f i s) = ∑ i ∈ l, mean w (f i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem mean_scale (w f : Spin V → ℝ) (c : ℝ) :
    mean w (fun s => c * f s) = c * mean w f := by
  simp only [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

def corr (w : Spin V → ℝ) (p : Finset V) := mean w (fun s => char s p)
def response (w : Spin V → ℝ) (pairs : Finset (Finset V)) (s : Spin V) :=
  ∑ p ∈ pairs, corr w p * char s p
def S (w : Spin V → ℝ) (pairs : Finset (Finset V)) := ∑ p ∈ pairs, (corr w p)^2
def J (w : Spin V → ℝ) (pairs : Finset (Finset V)) :=
  ∑ p ∈ pairs, ∑ r ∈ pairs, corr w p * corr w r * corr w ((p \ r) ∪ (r \ p))

theorem first_moment (w : Spin V → ℝ) (pairs : Finset (Finset V)) :
    mean w (response w pairs) = S w pairs := by
  unfold response S
  rw [mean_sum]
  simp only [mean_scale, corr, sq]

theorem second_moment (w : Spin V → ℝ) (pairs : Finset (Finset V)) :
    mean w (fun s => (response w pairs s)^2) = J w pairs := by
  have expansion (s : Spin V) : (response w pairs s)^2 =
      ∑ p ∈ pairs, ∑ r ∈ pairs, (corr w p * corr w r) * char s ((p \ r) ∪ (r \ p)) := by
    simp only [response, sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro r _
    rw [← char_mul]; ring
  simp_rw [expansion]
  rw [mean_sum]
  simp_rw [mean_sum, mean_scale]
  rfl

theorem variance (w : Spin V → ℝ) (normw : ∑ s, w s = 1) (pairs : Finset (Finset V)) :
    J w pairs - (S w pairs)^2 =
    mean w (fun s => (response w pairs s - S w pairs)^2) := by
  have h1 := first_moment w pairs
  have h2 := second_moment w pairs
  unfold mean at h1 h2 ⊢
  have expand (s : Spin V) : w s * (response w pairs s - S w pairs)^2 =
      w s * (response w pairs s)^2 - (w s * response w pairs s) * (2*S w pairs)
        + w s * (S w pairs)^2 := by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    h1, h2, normw]
  ring

theorem nonneg (w : Spin V → ℝ) (normw : ∑ s, w s = 1) (hw : ∀ s, 0 ≤ w s)
    (pairs : Finset (Finset V)) : 0 ≤ J w pairs - (S w pairs)^2 := by
  rw [variance w normw]
  exact Finset.sum_nonneg (fun s _ => mul_nonneg (hw s) (sq_nonneg _))

#print axioms char_mul
#print axioms variance
#print axioms nonneg

private def flipAt (v : V) (s : Spin V) (u : V) := if u=v then !(s u) else s u

private def flipEquiv (v : V) : Equiv.Perm (Spin V) :=
  ⟨flipAt v, flipAt v, fun s => by funext u; by_cases u=v <;> simp [flipAt, *],
    fun s => by funext u; by_cases u=v <;> simp [flipAt, *]⟩

private theorem flip_char (v : V) (s : Spin V) (p : Finset V) (hv : v ∈ p) :
    char (flipAt v s) p = -char s p := by
  unfold char
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v),
    ← Finset.prod_erase_mul _ (fun v => if v ∈ p then if s v then (1:ℝ) else -1 else 1)
      (Finset.mem_univ v)]
  have heq : (∏ u ∈ Finset.univ.erase v, if u ∈ p then if flipAt v s u then (1:ℝ) else -1 else 1) =
      ∏ u ∈ Finset.univ.erase v, if u ∈ p then if s u then 1 else -1 else 1 := by
    apply Finset.prod_congr rfl
    intro u hu
    simp [flipAt, Finset.ne_of_mem_erase hu]
  rw [heq]
  cases hs : s v <;> simp [flipAt, hv, hs]

private theorem char_sum (p : Finset V) :
    (∑ s : Spin V, char s p) = if p=∅ then (Fintype.card (Spin V) : ℝ) else 0 := by
  by_cases hp : p=∅
  · simp [hp, char]
  · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr hp
    have heq := Equiv.sum_comp (flipEquiv v) (fun s => char s p)
    change (∑ s : Spin V, char (flipAt v s) p) = ∑ s : Spin V, char s p at heq
    simp only [fun s => flip_char v s p hv] at heq
    rw [Finset.sum_neg_distrib] at heq
    rw [if_neg hp]
    linarith

private theorem symEmpty (p q : Finset V) :
    (p \ q) ∪ (q \ p) = ∅ ↔ q=p := by
  constructor
  · intro h
    ext v
    have hv : v ∉ (p \ q) ∪ (q \ p) := by simp [h]
    simp only [Finset.mem_union, Finset.mem_sdiff] at hv
    tauto
  · rintro rfl
    simp

private theorem extract (w : Spin V → ℝ) (pairs : Finset (Finset V)) (p : Finset V)
    (hp : p ∈ pairs) :
    (∑ s : Spin V, response w pairs s * char s p) =
      corr w p * Fintype.card (Spin V) := by
  simp only [response, Finset.sum_mul, mul_assoc, char_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, char_sum, symEmpty]
  simp [Finset.sum_ite_irrel, mul_ite, hp]

/-- A genuine finite-temperature probability on all spin configurations
detects every nonconstant Walsh component. One correlated marked pair
suffices to force a strictly positive fourth-order cross-seam correction. -/
theorem positive (w : Spin V → ℝ) (normw : ∑ s, w s = 1) (hw : ∀ s, 0 < w s)
    (pairs : Finset (Finset V)) {p : Finset V} (hp : p ∈ pairs) (hne : p ≠ ∅)
    (hc : corr w p ≠ 0) : 0 < J w pairs - (S w pairs)^2 := by
  classical
  have hwit : ∃ s, response w pairs s ≠ S w pairs := by
    by_contra! hh
    have hi := extract w pairs p hp
    simp_rw [hh] at hi
    rw [← Finset.mul_sum, char_sum, if_neg hne, mul_zero] at hi
    exact (mul_ne_zero hc (by exact_mod_cast Fintype.card_ne_zero)) hi.symm
  obtain ⟨s,hs⟩ := hwit
  rw [variance w normw]
  apply Finset.sum_pos'
  · intro a _
    exact mul_nonneg (hw a).le (sq_nonneg _)
  · exact ⟨s, Finset.mem_univ s, mul_pos (hw s) (sq_pos_of_ne_zero (sub_ne_zero.mpr hs))⟩

#print axioms positive
end
end PlaneVariance134
