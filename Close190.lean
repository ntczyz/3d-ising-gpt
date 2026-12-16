import Bracket189
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Comparing a finite prefix to fixed free and wired volumes. A common
all-open or all-shut reset removes dependence on the old state. -/
namespace Close190
open Filter Bracket189
open scoped Topology
noncomputable section

theorem reset {t q : ℝ} (h : t+q+t*q=1) (ht : 0≤t) (hq : 0≤q) (n : ℕ) :
    (2/5:ℝ)^n ≤ t^n+q^n := by
  by_cases a : (2/5:ℝ) ≤ t
  · exact (pow_le_pow_left (by norm_num) a n).trans (le_add_of_nonneg_right (by positivity))
  · have b : (2/5:ℝ) ≤ q := by
      by_contra c
      push_neg at a c
      nlinarith [mul_le_mul a.le c.le hq (by norm_num : (0:ℝ)≤2/5)]
    exact (pow_le_pow_left (by norm_num) b n).trans (le_add_of_nonneg_left (by positivity))

theorem decay (x : ℝ) (hx : 0≤x) (h : x≤1) (m : ℕ) :
    (1-x)^m ≤ 1/(1+(m:ℝ)*x) := by
  have pos : 0≤1-x:=sub_nonneg.mpr h
  rw [le_div_iff (by positivity)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    have a : (1-x)*(1+((m:ℝ)+1)*x)≤1+(m:ℝ)*x := by
      nlinarith only [show 0 ≤ ((m:ℝ)+1)*x^2 by positivity]
    exact (mul_le_mul_of_nonneg_left a (pow_nonneg pos _)).trans ih

theorem contraction {r : ℝ} (hr : 0≤r) (d : ℕ → ℝ)
    (start : d 0≤1) (step : ∀ m, d (m+1)≤r*d m) (m : ℕ) : d m ≤ r^m := by
  induction m with
  | zero => simpa using start
  | succ m ih =>
    rw [pow_succ']
    exact (step m).trans (mul_le_mul_of_nonneg_left ih hr)

theorem two_sides {L U l u x : ℝ} (hx : 0≤x) (hx' : x≤1) (m : ℕ)
    (a : l-(1-x)^m≤L) (b : U≤u+(1-x)^m) :
    U-L ≤ u-l+2/(1+(m:ℝ)*x) := by
  have e := decay x hx hx' m
  rw [show (2:ℝ)=1+1 by norm_num,add_div]
  linarith

theorem nested (L U g h : ℕ → ℝ) (v : ℝ)
    (ml : Monotone L) (mu : Antitone U)
    (box : Bracket g h v)
    (compare : ∀ j, ∀ ε : ℝ, 0<ε → ∃ m, g j-ε ≤ L m ∧ U m ≤ h j+ε)
    (inside : ∀ n, L n ≤ v ∧ v ≤ U n) : Bracket L U v := by
  refine ⟨ml,mu,inside,?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := box.closes (ε/3) (by linarith)
  obtain ⟨m,hl,hu⟩ := compare j (ε/3) (by linarith)
  exact ⟨m,by linarith⟩

theorem collapse (L U g h : ℕ → ℝ) (v : ℝ)
    (ml : Monotone L) (mu : Antitone U)
    (box : Bracket g h v) (inside : ∀ n, L n ≤ v ∧ v ≤ U n)
    (size : ℕ → ℕ)
    (a : ∀ j m, g j - (1-(2/5:ℝ)^(size j))^m ≤ L (j+m))
    (b : ∀ j m, U (j+m) ≤ h j + (1-(2/5:ℝ)^(size j))^m) :
    Bracket L U v := by
  apply nested L U g h v ml mu box _ inside
  intro j ε hε
  let x := (2/5:ℝ)^(size j)
  have hx : 0<x := by dsimp [x]; positivity
  have hx' : x≤1 := by
    simpa [x] using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤2/5) (by norm_num) (Nat.zero_le (size j))
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(ε*x))
  have y : 1/(1+(m:ℝ)*x)<ε := by
    rw [div_lt_iff (by positivity)] at hm ⊢
    nlinarith
  have z : (1-x)^m < ε := lt_of_le_of_lt (decay x hx.le hx' m) y
  exact ⟨j+m,(sub_le_sub_left z.le _).trans (a j m),
    (b j m).trans (add_le_add_left z.le _)⟩

#print axioms reset
#print axioms decay
#print axioms contraction
#print axioms two_sides
#print axioms nested
#print axioms collapse
end
end Close190
