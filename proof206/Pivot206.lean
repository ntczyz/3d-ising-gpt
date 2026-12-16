import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Cubic206
open Finset
open scoped BigOperators
noncomputable section

variable {K R : Type} [Field K] [Field R] [Algebra K R] {r : ℕ}

/-- One elementary row operation. Only independence over the indicated
    scalar field is used here. -/
theorem shear {u : Fin r → R} (h : LinearIndependent K u)
    {i j : Fin r} (hij : i ≠ j) (c : K) :
    LinearIndependent K (fun l => u l - if l = i then c • u j else 0) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg l
  have h₁ : ∑ a, g a • u a - (g i*c) • u j = 0 := by
    simp only [smul_sub, sum_sub_distrib] at hg
    simpa [smul_ite, smul_zero, mul_smul] using hg
  let b : Fin r → K := fun a => g a - if a = j then g i*c else 0
  have hb : ∑ a, b a • u a = 0 := by
    simpa [b, sub_smul, ite_smul, sum_sub_distrib] using h₁
  have hi : g i = 0 := by simpa [b, hij] using h b hb i
  simpa [b,hi] using h b hb l

/-- Among bounded independent frames choose one with minimal total pole.
    No elementary shear staying regular can reduce a pivot. -/
theorem reduced_frame (A : Subring R) (p : R → ℕ) (B : ℕ)
    {v : Fin r → R} (hv : LinearIndependent K v)
    (ha : ∀ i, v i ∈ A) (hp : ∀ i, p (v i) ≤ B) :
    ∃ u : Fin r → R, LinearIndependent K u ∧ (∀ i, u i ∈ A) ∧
      (∀ i, p (u i) ≤ B) ∧
      ∀ i j, i ≠ j → ∀ c : K, c • u j ∈ A →
        u i - c • u j ≠ 0 ∧ p (u i) ≤ p (u i - c • u j) := by
  classical
  let P := fun n : ℕ => ∃ u : Fin r → R, LinearIndependent K u ∧
    (∀ i, u i ∈ A) ∧ (∀ i, p (u i) ≤ B) ∧ ∑ i, p (u i) = n
  have ex : ∃ n, P n := ⟨_,v,hv,ha,hp,rfl⟩
  obtain ⟨u,hu,ua,up,hs⟩ := Nat.find_spec ex
  refine ⟨u,hu,ua,up,?_⟩
  intro i j hij c hc
  let w : Fin r → R := fun l => u l - if l = i then c • u j else 0
  have hw : LinearIndependent K w := shear hu hij c
  have wi : w i = u i - c • u j := by simp [w]
  refine ⟨wi ▸ hw.ne_zero i, ?_⟩
  by_contra! lt
  rw [←wi] at lt
  have wa (l) : w l ∈ A := by
    by_cases h : l = i
    · rw [h,wi]
      exact A.sub_mem (ua i) hc
    · simpa [w,h] using ua l
  have wp (l) : p (w l) ≤ p (u l) := by
    by_cases h : l = i
    · rw [h]
      exact lt.le
    · simp [w,h]
  have hmin := Nat.find_min' ex (m := ∑ l, p (w l))
    ⟨w,hw,wa,fun l => (wp l).trans (up l),rfl⟩
  rw [←hs] at hmin
  exact (not_lt_of_ge hmin) (sum_lt_sum (fun l _ => wp l) ⟨i,mem_univ _,lt⟩)

/-- Pole numbers are the integral ones, namely minus the valuation at a
    rational point. The convention at zero is harmless for upper bounds. -/
structure Place (R : Type) [Field R] where
  A : Subring R
  p : R → ℕ
  zero : p 0 = 0
  one : p 1 = 0
  mul : ∀ {x y}, x ∈ A → y ∈ A → x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  add : ∀ {x y}, x ∈ A → y ∈ A → p (x+y) ≤ max (p x) (p y)
  sub : ∀ {x y}, x ∈ A → y ∈ A → p (x-y) ≤ max (p x) (p y)
  drop : ∀ {x y}, x ∈ A → y ∈ A → x ≠ 0 → y ≠ 0 →
    p x = p y → x-y ≠ 0 → p (x-y) < p x

namespace Place
variable (P : Place R)

theorem cap {v : Fin r → R} (hv : LinearIndependent K v)
    (ha : ∀ i, v i ∈ P.A) {B : ℕ} (hp : ∀ i, P.p (v i) ≤ B) :
    r ≤ B + 1 := by
  obtain ⟨u,hu,ha',hp',red⟩ := reduced_frame P.A P.p B hv ha hp
  let f : Fin r → Fin (B+1) := fun i => ⟨P.p (u i), Nat.lt_succ_of_le (hp' i)⟩
  have inj : Function.Injective f := by
    intro i j he
    by_contra hij
    have h := red i j hij 1 (by simpa using ha' j)
    rw [one_smul] at h
    exact (not_lt_of_ge h.2) (P.drop (ha' i) (ha' j) (hu.ne_zero i)
      (hu.ne_zero j) (congrArg Fin.val he) h.1)
  simpa using Fintype.card_le_of_injective f inj

theorem power {x : R} (h : x ∈ P.A) (hx : x ≠ 0) (k : ℕ) :
    P.p (x^k) = k * P.p x := by
  induction k with
  | zero => simp [P.one]
  | succ k ih =>
    rw [pow_succ, P.mul (P.A.pow_mem h _) h (pow_ne_zero _ hx) hx, ih, Nat.succ_mul]

end Place
#print axioms shear
#print axioms reduced_frame
#print axioms Place.cap
#print axioms Place.power
end
end Cubic206
