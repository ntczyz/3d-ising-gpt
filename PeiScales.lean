import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PeiScales
open scoped BigOperators

def bit (b : Bool) : ℝ := if b then 1 else 0
theorem local_indicator {E : Type*} [Fintype E] (x y : E → Bool)
    (f : (E → Bool) → Bool) (order : ∀ i, x i = true → y i = true) :
    |bit (f x)-bit (f y)| ≤ ∑ i, (bit (y i)-bit (x i)) := by
  classical
  have pos (i : E) : 0≤bit (y i)-bit (x i) := by
    have _o := order i
    cases h : x i <;> cases k : y i <;> simp_all [bit]
  have unit : |bit (f x)-bit (f y)| ≤ 1 := by
    cases f x <;> cases f y <;> norm_num [bit]
  by_cases h : x=y
  · subst y; simp
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! none; exact h (funext none)
    have at_i : bit (y i)-bit (x i) = 1 := by
      have _o := order i
      cases hx : x i <;> cases hy : y i <;> simp_all [bit]
    have b := Finset.single_le_sum (f := fun i => bit (y i)-bit (x i))
      (fun i _ => pos i) (Finset.mem_univ i)
    exact unit.trans (at_i ▸ b)

-- For an ordered coupling, the discrepancy of any local event is
-- bounded by the sum of one-edge marginal discrepancies (Lemma 8.3).
theorem local_event {Ω E : Type*} [Fintype Ω] [Fintype E]
    (p X Y : Ω → ℝ) (lower upper : Ω → E → ℝ)
    (hp : ∀ s, 0≤p s)
    (locality : ∀ s, |X s-Y s| ≤ ∑ e : E, (upper s e-lower s e)) :
    |(∑ s, p s*X s)-(∑ s, p s*Y s)| ≤
    ∑ e, ((∑ s, p s*upper s e)-(∑ s, p s*lower s e)) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ s, |p s*X s-p s*Y s| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ s, ∑ e : E, (p s*upper s e-p s*lower s e) := by
      apply Finset.sum_le_sum; intro s _
      simpa only [← mul_sub, abs_mul, abs_of_nonneg (hp s), Finset.mul_sum]
        using mul_le_mul_of_nonneg_left (locality s) (hp s)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.sum_sub_distrib]

-- n=log(box size). This proves log-slack absorption with an explicit
-- (non-optimal) constant and takes the square root of the estimate.
theorem absorb (n d a C X : ℝ) (hn : 0≤n) (hC : 0≤C) (slack : 2*a<d)
    (input : X^2 ≤ C*(1+n)*Real.exp (-d*n)) :
    X ≤ (1+C*(1+1/(d-2*a)))*Real.exp (-a*n) := by
  let s := d-2*a
  have hs : 0<s := sub_pos.mpr slack
  have hsn : 0≤s*n := mul_nonneg hs.le hn
  have one : 1≤Real.exp (s*n) := Real.one_le_exp hsn
  have lin : s*n ≤ Real.exp (s*n) := by linarith [Real.add_one_le_exp (s*n)]
  have w : 1+n ≤ (1+1/s)*Real.exp (s*n) := by
    have div : n ≤ Real.exp (s*n)/s := (le_div_iff hs).mpr (by simpa only [mul_comm n s] using lin)
    calc 1+n ≤ Real.exp (s*n)+Real.exp (s*n)/s := add_le_add one div
         _ = _ := by ring
  let M := C*(1+1/s)
  have hM : 0≤M := mul_nonneg hC (by positivity)
  have bound : X^2 ≤ M*Real.exp (-(a*n+a*n)) := by
    calc X^2 ≤ C*(1+n)*Real.exp (-d*n) := input
         _ ≤ C*((1+1/s)*Real.exp (s*n))*Real.exp (-d*n) :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w hC) (Real.exp_pos _).le
         _ = M*(Real.exp (s*n)*Real.exp (-d*n)) := by dsimp [M]; ring
         _ = _ := by rw [← Real.exp_add]; congr 2; dsimp [s]; ring
  have ep := Real.exp_pos (-a*n)
  have sq : Real.exp (-(a*n+a*n)) = Real.exp (-a*n)^2 := by
    rw [neg_add,Real.exp_add,pow_two,neg_mul]
  rw [sq] at bound
  change X ≤ (1+M)*Real.exp (-a*n)
  have hp : 0≤(1+M)*Real.exp (-a*n) := by positivity
  have cap : M ≤ (1+M)^2 := by nlinarith only [sq_nonneg M,hM]
  have b := bound.trans (mul_le_mul_of_nonneg_right cap (sq_nonneg _))
  rw [← mul_pow] at b
  exact (abs_le_of_sq_le_sq' b hp).2

-- Exponents in Lemma 8.2 and the final inequality of Theorem 1.2.
theorem energy_balance : (26:ℝ)/54-1/2 = -(1/54) ∧ 2*(1:ℝ)/110<1/54 := by norm_num
theorem arm_balance :
    (16:ℝ)/11330-(34/11330)/2 = -(1/11330) ∧
    3*(34:ℝ)/11330-1/110 = -(1/11330) ∧ 2*(1:ℝ)/23000<1/11330 := by norm_num

-- The three terms in the arm bound, at the indicated log scales,
-- all have exactly the same power before absorbing the logarithm.
theorem three_terms (n : ℝ) :
    Real.exp (16*(n/11330))*Real.exp (-(34*n/11330)/2) = Real.exp (-n/11330) ∧
    Real.exp (3*(34*n/11330))*Real.exp (-n/110) = Real.exp (-n/11330) := by
  constructor <;> rw [← Real.exp_add] <;> congr 1 <;> ring
#print axioms local_indicator
theorem energy_rate (n C D : ℝ) (hn : 0≤n) (hC : 0≤C)
    (input : D^2 ≤ C*(1+n)*Real.exp (-(1/54)*n)) :
    D ≤ (1+C*(1+1/((1:ℝ)/54-2/110)))*Real.exp (-(1/110)*n) := by
  apply absorb n (1/54) (1/110) C D hn hC (by norm_num) at input
  convert input using 1
  ring
theorem arm_rate (n C m : ℝ) (hn : 0≤n) (hC : 0≤C)
    (input : m^2 ≤ C*(1+n)*Real.exp (-(1/11330)*n)) :
    m ≤ (1+C*(1+1/((1:ℝ)/11330-2/23000)))*Real.exp (-(1/23000)*n) := by
  apply absorb n (1/11330) (1/23000) C m hn hC (by norm_num) at input
  convert input using 1
  ring
#print axioms arm_rate
end PeiScales
