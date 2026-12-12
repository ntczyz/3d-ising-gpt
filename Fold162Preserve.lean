import Fold162Dual
open Finset Tile148 Classical Fold160 Fold161
open scoped BigOperators
noncomputable section
namespace Fold162
variable {n : ℕ}

def nn (z : C) := 0≤z.1 ∧ 0≤z.2

theorem nn_mul {p q : C} (a : nn p) (b : nn q) : nn (mul p q) :=
  ⟨add_nonneg (mul_nonneg a.1 b.1) (mul_nonneg a.2 b.2),
    add_nonneg (mul_nonneg a.1 b.2) (mul_nonneg a.2 b.1)⟩

theorem nn_update {p q : ArrayC n} (hp : positive p) (hq : positive q) (S : Finset (Key n)) :
    positive (update p q S) := by
  intro e
  rw [update]
  split
  · exact ⟨mul_nonneg (hp e).2 (hq e).1,mul_nonneg (hp e).1 (hq e).2⟩
  · exact ⟨mul_nonneg (hp e).1 (hq e).1,mul_nonneg (hp e).2 (hq e).2⟩

theorem nn_adjust {p : ArrayC (n+1)} (h : positive p) (S : Finset (Key n)) :
    positive (adjust p S) := by
  have r (b : Bool) : positive (lower p b) := fun _ => h _
  have f := nn_update (r false) (r true) S
  rintro ⟨v,_|i⟩
  · exact nn_mul (f (v,none)) (nn_mul (h (Fin.cons false v,some 0)) (h (Fin.cons true v,some 0)))
  · exact f (v,some i)

theorem nn_merge {p : ArrayC n} (h : positive p) : positive (merge p) := by
  have l (e : Key n) : nn (forwardPart p e) := by
    rw [forwardPart]
    split
    · exact h e
    · exact ⟨zero_le_one,le_rfl⟩
  have r (e : Key n) : nn (reversePart p e) := by
    rw [reversePart]
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · exact h e
  exact fun e => nn_mul (l e) (r (back e))

theorem physical_nn {a b c p q r : ℕ} (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r)
    {K : ℝ} (k : 0≤K) : positive (Fold160.init ha hb hc K) := by
  intro e
  rw [Fold160.init]
  split
  · exact ⟨(Real.cosh_pos K).le,by
      change 0 ≤ Real.sinh K
      rw [Real.sinh_eq]
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem Z_nonneg {p : ArrayC n} (h : positive p) : 0 ≤ Z p := by
  rw [character_sum]
  exact mul_nonneg (by positivity) (sum_nonneg (fun S _ => nonneg h S))

def passes (p : ArrayC n) : Prop :=
  intact p ∧ ∀ x ∈ fixed (both p),mono read (forcedOn p) x=1

theorem precisely {p : ArrayC n} (h : positive p) : passes p ↔ 0 < Z p := by
  by_cases a : intact p
  · rw [criterion h a,passes,and_iff_right a]
  · have d : ¬passes p := fun y => a y.1
    unfold intact at a
    push_neg at a
    obtain ⟨e,g⟩ := a
    simp [d,dead p e g]

#print axioms nn_adjust
#print axioms nn_merge
#print axioms physical_nn
#print axioms precisely
end Fold162
