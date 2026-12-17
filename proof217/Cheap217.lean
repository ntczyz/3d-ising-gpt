import Kernel202
set_option autoImplicit false
namespace Squeeze217
open Finset
noncomputable section

theorem vpin (a b c : ℝ) (h : a≤1) (l : b≤1) (q : a*b≤c) :
    1-c≤(1-a)+(1-b) := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr l)]

theorem lossAlong (G : ℕ→ℝ) (n : ℕ) (g : ℝ) (u : G 0=1)
    (v : ∀i<n, G i≤1 ∧ G i*g≤G (i+1)) (h : g≤1) : 1-G n≤n*(1-g) := by
  induction n with
  | zero => simp [u]
  | succ n ih =>
    specialize ih (fun i hi => v i (by omega))
    obtain ⟨a,b⟩ := v n (by omega)
    rw [Nat.cast_succ]
    linarith only [ih,vpin _ _ _ a h b]

theorem rankOne3 {I : Type*} (E : Finset I) (f : I→ℝ) (g : I→I→I→ℝ)
    (h : ∀ i∈E,∀j∈E,∀k∈E,f i*f j*f k≤g i j k) :
    (∑i∈E,f i)^3≤∑i∈E,∑j∈E,∑k∈E,g i j k := by
  rw [pow_succ,sq]
  simp only [sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro k hk
  rw [show f k*f j*f i=f i*f j*f k by ring]
  exact h i hi j hj k hk

theorem chainGKS (G : ℕ→ℝ) (n : ℕ) (g : ℝ) (u : G 0=1)
    (v : ∀i<n, G i*g≤G (i+1)) (h : 0≤g) : g^n≤G n := by
  induction n with
  | zero => simp [u]
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (ih (fun i hi => v i (by omega))) h).trans
      (v n (by omega))

theorem cheapBlock (R C V m δ : ℝ) (p : 0<R)
    (u : R^6*(1-V)≤(R^7-R^5)*δ) (q : V-C/R≤m^2) :
    1-m^2 ≤ R*δ+(C-δ)/R := by
  have h : R*(1-V) ≤ (R^2-1)*δ := by
    apply le_of_mul_le_mul_left _ (pow_pos p 5)
    linarith only [u]
  have j := (le_div_iff p).mp (show V-m^2≤C/R by linarith)
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff p).mpr
  linarith only [h,j]

theorem discreteOpt (g m : ℝ) (p : g≤1)
    (h : ∀r : ℕ,0<r → 1-m^2 ≤ (r:ℝ)*(1-g)+(6-(1-g))/r) (u : m^2≤1) :
    (1-m^2)^2≤24*(1-g) := by
  let s := 1-m^2
  let d := 1-g
  change s^2≤24*d
  have x : 0≤s := sub_nonneg.mpr u
  have y : 0≤d := sub_nonneg.mpr p
  have q (r : ℕ) (e : 0<r) : s*(r:ℝ)≤d*(r:ℝ)^2+6-d := by
    have j : (0:ℝ)<r := by exact_mod_cast e
    have b : s-(r:ℝ)*d≤(6-d)/r := sub_le_iff_le_add'.mpr (h _ e)
    linarith only [(le_div_iff j).mp b]
  rcases eq_or_lt_of_le y with z|t
  · rw [←z]
    have b : s=0 := by
      by_contra a
      have w := lt_of_le_of_ne x (Ne.symm a)
      obtain ⟨r,hr⟩ := exists_nat_gt (6/s)
      have j : (0:ℝ)<r := lt_trans (by positivity) hr
      have l := q r (by exact_mod_cast j)
      rw [←z] at l
      linarith only [(div_lt_iff w).mp hr,l]
    rw [b]
    norm_num
  let r := ⌊s/(2*d)⌋₊+1
  have a := Nat.floor_le (show 0≤s/(2*d) by positivity)
  have b : (r:ℝ) - 1 ≤ s/(2*d) := by
    dsimp only [r]
    rw [Nat.cast_succ,add_sub_cancel_right]
    exact a
  have c : s/(2*d)<(r:ℝ) := by
    dsimp only [r]
    rw [Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  have l := (le_div_iff (by positivity)).mp b
  have w := (div_lt_iff (by positivity)).mp c
  have e : (2*d*(r:ℝ)-s)^2≤(2*d)^2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  linarith only [e,mul_le_mul_of_nonneg_left (q r (Nat.succ_pos _)) y]

#print axioms vpin
#print axioms lossAlong
#print axioms chainGKS
#print axioms rankOne3
#print axioms cheapBlock
#print axioms discreteOpt
end
end Squeeze217
