import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Pole99
open BigOperators

variable {P K : Type*} [CommRing P] [Field K]

-- For the physical application P=Z[x], K=Q(x), and U is the squarefree
-- common multiple of the finitely many bare even-sector denominators.
def Cleared (f : P →+* K) (U : P) (n : ℕ) (a : K) : Prop :=
  ∃ A : P, (f U)^n*a = f A

variable {f : P →+* K} {U : P}

theorem sum_two {n : ℕ} {a b : K} (ha : Cleared f U n a)
    (hb : Cleared f U n b) : Cleared f U n (a+b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  exact ⟨A+B, by rw [mul_add,hA,hB,map_add]⟩

theorem subtract {n : ℕ} {a b : K} (ha : Cleared f U n a)
    (hb : Cleared f U n b) : Cleared f U n (a-b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  exact ⟨A-B, by rw [mul_sub,hA,hB,map_sub]⟩

theorem product {n m : ℕ} {a b : K} (ha : Cleared f U n a)
    (hb : Cleared f U m b) : Cleared f U (n+m) (a*b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨A*B,?_⟩
  rw [pow_add,map_mul,←hA,←hB]
  ring

theorem raise {n m : ℕ} {a : K} (h : n≤m) (ha : Cleared f U n a) :
    Cleared f U m a := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨A*U^k,?_⟩
  rw [pow_add,map_mul,map_pow,←hA]
  ring

theorem finite_sum {I : Type*} (s : Finset I) (g : I → K) (n : ℕ)
    (h : ∀ i∈s, Cleared f U n (g i)) : Cleared f U n (∑ i∈s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact sum_two (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

-- Removing a single bare denominator costs at most one copy of U.
theorem divide_once {n : ℕ} {a : K} (g : P) (hg : g ∣ U) (nz : f g≠0)
    (h : Cleared f U n a) : Cleared f U (n+1) (a/f g) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨w,hw⟩ := hg
  refine ⟨A*w,?_⟩
  rw [pow_succ,map_mul,←hA]
  calc
    (f U)^n*f U*(a/f g) = (f U)^n*a*(f U/f g) := by ring
    _ = _ := by rw [hw,map_mul]; field_simp

-- Diagonal Walsh equation. The vacuum coordinate has been projected out;
-- every remaining equation has multiplier 1-x^k with positive even k.
theorem diagonal {I : Type*} (g : I → P) (v b : I → K) (n : ℕ)
    (coeff : ∀ i, f (g i)*v i=b i) (nz : ∀ i, f (g i)≠0)
    (factor : ∀ i, g i ∣ U) (prior : ∀ i, Cleared f U n (b i)) :
    ∀ i, Cleared f U (n+1) (v i) := by
  intro i
  have heq : v i=b i/f (g i) := (eq_div_iff (nz i)).2 (by
    rw [mul_comm,coeff])
  rw [heq]
  exact divide_once _ (factor i) (nz i) (prior i)

-- Dividing series by a unit with constant term 1 preserves the pole
-- filtration, including the final λ^d and left-right normalization.
theorem unit_division (A B Q : ℕ → K)
    (ha : ∀ n, Cleared f U n (A n)) (hb : ∀ n, Cleared f U n (B n))
    (rec : ∀ n, Q n = A n -
      ∑ i ∈ Finset.range n, B (n-i)*Q i) :
    ∀ n, Cleared f U n (Q n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [rec n]
    apply subtract (ha n)
    apply finite_sum
    intro i hi
    have ilt := Finset.mem_range.mp hi
    have result := product (hb (n-i)) (ih i ilt)
    simpa [Nat.sub_add_cancel (Nat.le_of_lt ilt)] using result

end Pole99
