import Mass214
import Bridge202
namespace Boundary214
open Finset Bridge202
noncomputable section

def linearB (u : ℕ → ℝ) (n : ℕ) :=
  (n:ℝ)-2*∑ i∈range n,((n:ℝ)-((i:ℝ)+1))*u (i+1)

theorem linear_shift (u : ℕ → ℝ) (n : ℕ) :
    linearB u (n+1)-linearB u n=1-2*∑ i∈range n,u (i+1) := by
  have aux : (∑ i ∈ range n,((n:ℝ)+1-(i+1))*u (i+1)) =
      ∑ i ∈ range n,((n:ℝ)-(i+1))*u (i+1) + ∑ i∈range n, u (i+1) := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [linearB,linearB,sum_range_succ,Nat.cast_add,Nat.cast_one,aux]
  ring

theorem firstTwo (u : ℕ → ℝ) (n : ℕ) :
    linearB u (n+2)-2*linearB u (n+1)+linearB u n = -2*u (n+1) := by
  have b := linear_shift u (n+1)
  rw [sum_range_succ] at b
  linarith only [linear_shift u n,b]

theorem size_linear {I : Type*} (E : Finset I) (w : I → ℝ) (z : I → ℂ)
    (h : ∀ i∈E, Complex.abs (z i)=1) (one : ∑ i∈E,w i=1) (n : ℕ) :
    (n:ℝ)*B E w z n=linearB (moment E w z) n := by
  by_cases hn : n=0
  · simp [hn,linearB]
  have q : (n:ℝ)≠0 := by exact_mod_cast hn
  have e := congrArg (fun x : ℝ => (n:ℝ)*x) (weighted_moment E w z n (by omega) one h)
  dsimp only at e
  rw [mul_sum] at e
  have k : ∀ i : ℕ, (n:ℝ)*(2*(1-((i:ℝ)+1)/n)*moment E w z (i+1)) =
      2*(((n:ℝ)-(i+1))*moment E w z (i+1)) := by
    intro i
    field_simp
    ring
  simp_rw [k] at e
  rw [←mul_sum] at e
  unfold linearB
  linarith

theorem AbelExact (u B : ℕ → ℝ) (r M : ℝ) (h : 0 < r) (hr : r<1)
    (bound : ∀ n,0≤ B n ∧ B n≤3) (stable : ∀ n : ℕ, (n:ℝ)*B n=linearB u n)
    (mag : HasSum (fun n => u (n+1)*r^(n+1)) ((1-M)/2)) :
    HasSum (fun n => scale r n*B n) M := by
  let a := linearB u
  have q : Summable (fun n => a n*r^n) := by
    have b := (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rwa [Real.norm_of_nonneg h.le] : ‖r‖ < 1)).summable.mul_right 3
    apply Summable.of_nonneg_of_le _ _ b
    · intro n
      have t := (bound n).1
      rw [show a n=(n:ℝ)*B n from (stable n).symm]
      positivity
    · intro n
      rw [show a n=(n:ℝ)*B n from (stable n).symm]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (bound n).2 (Nat.cast_nonneg (α:=ℝ) n)) (pow_nonneg h.le n)]
  obtain ⟨S,s⟩ := q
  have a0 : a 0 = 0 := by simp [a,linearB]
  have a1 : a 1 = 1 := by simp [a,linearB]
  have s1 : HasSum (fun n => a (n+1)*r^(n+1)) S := by
    simpa [a0] using (hasSum_nat_add_iff' 1).mpr s
  have s2 : HasSum (fun n => a (n+2)*r^(n+2)) (S-r) := by
    simpa [a0,a1,sum_range_succ] using (hasSum_nat_add_iff' 2).mpr s
  have e : HasSum (fun n => -2*(u (n+1)*r^(n+1))) ((S-r)/r-2*S+S*r) := by
    apply (((s2.div_const r).sub (s1.mul_left 2)).add (s.mul_right r)).congr_fun
    intro n
    have g : a (n+2)-2*a (n+1)+a n= -2*u (n+1) := firstTwo u n
    rw [←mul_assoc,←g,pow_succ r (n+1),pow_succ r n]
    field_simp
    ring
  have y := e.unique (mag.mul_left (-2))
  have v : (1-r)^2/r*S=M := by
    have f := congrArg (fun x : ℝ => r*x) y
    dsimp only at f
    field_simp at f ⊢
    linarith
  rw [←v]
  apply (s.mul_left ((1-r)^2/r)).congr_fun
  intro n
  rw [scale,show a n=(n:ℝ)*B n from (stable n).symm]
  ring

#print axioms linear_shift
#print axioms firstTwo
#print axioms size_linear
#print axioms AbelExact
end
end Boundary214
