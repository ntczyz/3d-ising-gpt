import Reset223
set_option autoImplicit false
namespace Field223
open Finset Real
variable {V : Type} [DecidableEq V] {S : Finset V} {i : V} {J : V→V→ℝ} {h g : V→ℝ}

theorem inheritPin (f : ∀i j, 0≤J i j) {x : ℝ} (e : |x|≤1)
    (d : dominates S h g) (i : V) : dominates S (pin J h i 1) (pin J g i x) := by
  intro j w
  unfold pin
  apply (abs_add _ _).trans
  rw [abs_mul,abs_of_nonneg (add_nonneg (f i j) (f j i))]
  exact add_le_add (d j w) (mul_le_mul_of_nonneg_right e (add_nonneg (f i j) (f j i)))

variable [Fintype V]
theorem transport (r : i∉S) (dom : |g i|≤h i)
    (Z : Claims (insert i S) J (replaceAt i h 0) (replaceAt i g 0))
    (H : Claims S J (pin J h i 1) (pin J h i (-1)))
    (A : Claims S J (pin J h i 1) (pin J g i 1))
    (B : Claims S J (pin J h i 1) (pin J g i (-1))) : Claims (insert i S) J h g := by
  have hh := (abs_nonneg _).trans dom
  obtain ⟨L,R⟩ := abs_le.mp dom
  have P := exp_pos (g i)
  have u := one_le_exp_iff.mpr hh
  have k := exp_le_exp.mpr R
  have l : 1≤exp (h i)*exp (g i) := by
    rw [←exp_add,one_le_exp_iff]
    linarith
  constructor
  · have w := mul_le_mul_of_nonneg_left Z.1 (show (0:ℝ)≤2 by norm_num)
    rw [zeroFieldPart J g i r,zeroFieldPart J h i r] at w
    have m := (mul_le_mul_left (exp_pos _)).mp w
    apply (mul_le_mul_left (show (0:ℝ)<2 by norm_num)).mp
    rw [partitionStep J g r,partitionStep J h r]
    exact mul_le_mul_of_nonneg_left
      (growZ _ _ _ _ _ _ (partitionPos _ _ _) A.1 B.1 m P k l) (exp_pos _).le
  · intro c
    have m : 1≤odds S J h i := (one_le_div (partitionPos _ _ _)).mpr H.1
    have j : 0<odds S J g i := div_pos (partitionPos _ _ _) (partitionPos _ _ _)
    rw [mixVariance J h c r,mixVariance J g c r]
    refine transition _ _ _ _ _ _ _ _ _ _ m j P u k l (A.2 c) (B.2 c) ?_ _
    intro y
    have w := Z.2 (replaceAt i c (y/2))
    rw [zeroFieldVar J h c i r,zeroFieldVar J g c i r] at w
    exact w

#print axioms inheritPin
#print axioms transport
end Field223
