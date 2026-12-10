import ForkTrain144

namespace SignedTrain144
open ForkTrain144
open scoped BigOperators

/-- The physical endpoint, evaluated in the true two-leaf transfer eigenbasis. -/
def lastWeight : Quad :=
  (ip ve[0]! vo[2]! * ip ve[0]! vo[2]!) /
    (ip ve[0]! ve[0]! * ip vo[2]! vo[2]!)

theorem cap_endpoint : lastWeight=⟨1049/23474,-105/23474⟩ ∧
    norm lastWeight=64/1138489 ∧ a 2=b 2 / c 2 ∧
    b 2=⟨109/12,-11/12⟩ := by native_decide

theorem endpoint_pos (s : ℝ) (hs : 0<s) (hh : s^2=97) :
    0<eval s lastWeight := by
  have hi : s<9849/1000 := by nlinarith
  rw [cap_endpoint.1]
  norm_num [eval]
  linarith

/-- Raw two-spin transfer characteristic polynomials before Perron normalization. -/
theorem one_leaf_transfer (x : ℝ) :
    (x-1)*(x-1/9)-(1/3)*(1/27)=x^2-10*x/9+8/81 ∧
    (x-1/3)^2-(1/9)^2=(x-4/9)*(x-2/9) := by constructor <;> ring

theorem one_leaf_roots (q x : ℝ) (hq : q^2=17) :
    (x-(5+q)/9)*(x-(5-q)/9) = x^2-10*x/9+8/81 := by
  linear_combination -hq/81

theorem signed_spectrum (s q : ℝ) (hs : 0<s) (hh : s^2=97)
    (hq : 0<q) (hq2 : q^2=17) :
    let b := (109-11*s)/12
    let c := (5-q)/(5+q)
    0<b ∧ b<c ∧ c<1 ∧ b/2<2/(5+q) ∧ 4/(5+q)<1/2 ∧
    b/2<1/3 ∧ 0<2/(5+q) := by
  have lo : 9848/1000<s := by nlinarith
  have hi : s<9849/1000 := by nlinarith
  have lq : 4<q := by nlinarith
  have uq : q<17/4 := by nlinarith
  have den : 0<5+q := by linarith
  have hb := (rate_order s hs hh).1
  have hb' : (109-11*s)/12<3/40 := by linarith
  have hc : (3/40:ℝ)<(5-q)/(5+q) := (lt_div_iff den).2 (by linarith)
  have ho : (3/40:ℝ)<2/(5+q) := (lt_div_iff den).2 (by linarith)
  dsimp
  exact ⟨hb,hb'.trans hc,(div_lt_iff den).2 (by linarith),
    (by linarith), (div_lt_iff den).2 (by linarith), (by linarith), by positivity⟩

theorem signed_residue_propagation (b : ℝ) (hb : 0<b) (hs : b<3/40)
    (A : ℝ → ℝ) (hA : ∀ z ≥ 40, A z ≠ 0) (r : ℕ → ℝ) (hr : r 0≠0)
    (step : ∀ n, r (n+1)= A ((2/b)/b^(n+1))/b * r n) : ∀ n, r n≠0 := by
  have small : b<1 := by linarith
  have start : 3 < 2/b := (lt_div_iff hb).2 (by linarith)
  intro n
  induction n with
  | zero => exact hr
  | succ n ih =>
    have pw : b^n ≤ 1 := pow_le_one n hb.le small.le
    have ub : b^(n+1) ≤ b := by
      rw [pow_succ]; simpa using mul_le_mul_of_nonneg_right pw hb.le
    have atPole : 40 ≤ (2/b)/b^(n+1) :=
      (le_div_iff (pow_pos hb _)).2 (by linarith)
    rw [step]
    exact mul_ne_zero (div_ne_zero (hA _ atPole) hb.ne') ih

/-- Independent shifted iterates in the same physical Gram family exclude
every eventually valid constant-coefficient scalar recurrence. -/
theorem signed_gram_obstruction
    (v : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (k : ℕ) (I : Finset ℕ) (d : ℕ → ℝ)
    (lin : (∀ n, ∑ j ∈ I, d j*v (k+j) n=0) → ∀ j ∈ I, d j=0)
    (gramSq : ∀ n, (∑ j ∈ I, d j*v (k+j) n)^2 ≤
        ∑ i ∈ I, ∑ j ∈ I, d i*d j*s (2*k+i+j))
    (rel : ∀ n ≥ k, ∑ j ∈ I, d j*s (n+j)=0) : ∀ j ∈ I, d j=0 := by
  have rows (i : ℕ) : ∑ j ∈ I, d j*s (2*k+i+j)=0 :=
    rel _ (by omega)
  have total : (∑ i ∈ I, ∑ j ∈ I, d i*d j*s (2*k+i+j))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [show (∑ j ∈ I, d i*d j*s (2*k+i+j)) =
        d i*∑ j ∈ I, d j*s (2*k+i+j) by simp [Finset.mul_sum,mul_assoc]]
    rw [rows,mul_zero]
  apply lin
  intro n
  have nonpos := gramSq n
  rw [total] at nonpos
  nlinarith [sq_nonneg (∑ j ∈ I, d j*v (k+j) n)]

#print axioms cap_endpoint
#print axioms endpoint_pos
#print axioms one_leaf_transfer
#print axioms one_leaf_roots
#print axioms signed_spectrum
#print axioms signed_residue_propagation
#print axioms signed_gram_obstruction
end SignedTrain144
