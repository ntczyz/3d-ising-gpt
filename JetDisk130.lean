import WallNorm130
import WallGas130
import WienerGas130
import RectDisk130
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace JetDisk130
open scoped BigOperators
open WallNorm130
noncomputable section
abbrev Series := PowerSeries ℝ
def c (f : Series) (n : Nat) := PowerSeries.coeff ℝ n f
def N (d : Nat) (r : ℝ) (f : Series) := size d r (c f)

theorem coefficient_product (d k : Nat) (hk : k≤d) (f g : Series) :
    c (f*g) k=conv d (c f) (c g) k := by
  unfold c conv
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun p => PowerSeries.coeff ℝ p.1 f * PowerSeries.coeff ℝ p.2 g) k]
  let F := fun i => PowerSeries.coeff ℝ i f * PowerSeries.coeff ℝ (k-i) g
  change (∑ i ∈ Finset.range (k+1),F i)=_
  have loc (i : Nat) : (∑ j ∈ Finset.range (d+1),if k=i+j then
      PowerSeries.coeff ℝ i f * PowerSeries.coeff ℝ j g else 0) =
      if i≤k then F i else 0 := by
    by_cases hi : i≤k
    · rw [if_pos hi,Finset.sum_eq_single_of_mem (k-i) (Finset.mem_range.mpr (by omega))]
      · rw [if_pos (by omega)]
      · intro j _ hj
        rw [if_neg (by omega)]
    · rw [if_neg hi,Finset.sum_eq_zero]
      intro j _
      exact if_neg (by omega)
  simp_rw [loc]
  calc
    _ = ∑ i ∈ Finset.range (k+1),if i≤k then F i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (by have h := Finset.mem_range.mp hi; omega)]
    _ = _ := Finset.sum_subset (Finset.range_subset.mpr (by omega)) (by
      intro i _ hi
      rw [Finset.mem_range] at hi
      exact if_neg (by omega))

theorem mul_bound (d : Nat) (r : ℝ) (hr : 0≤r) (f g : Series) :
    N d r (f*g)≤N d r f*N d r g := by
  apply le_trans _ (convolution d r hr (c f) (c g))
  unfold N size
  apply le_of_eq (Finset.sum_congr rfl _)
  intro k hk
  rw [coefficient_product d k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

theorem add_bound (d : Nat) (r : ℝ) (hr : 0≤r) (f g : Series) :
    N d r (f+g)≤N d r f+N d r g := by
  unfold N size c
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [map_add,←add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add _ _) (pow_nonneg hr i)

theorem nonneg (d : Nat) (r : ℝ) (hr : 0≤r) (f : Series) : 0≤N d r f := by
  unfold N size
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr k))
theorem zero (d : Nat) (r : ℝ) : N d r 0=0 := by simp [N,size,c]
theorem one (d : Nat) (r : ℝ) : N d r 1=1 := by
  have h : c 1=unit := funext (fun k => PowerSeries.coeff_one k)
  exact (congrArg (size d r) h).trans (size_one d r)
theorem neg (d : Nat) (r : ℝ) (f : Series) : N d r (-f)=N d r f := by simp [N,c,size]
theorem variable_power (d k : Nat) (r : ℝ) (hr : 0≤r) :
    N d r ((PowerSeries.X : Series)^k)≤r^k := by
  have h : c ((PowerSeries.X : Series)^k)=monomial k :=
    funext (fun n => PowerSeries.coeff_X_pow n k)
  exact (congrArg (size d r) h).le.trans (mono_size d k r hr)

open WallGas130
variable {B : Type} [DecidableEq B] (G : Grid B)
def weights (_ : B) := (PowerSeries.X : Series)
theorem constant_one (u : Finset B) :
    PowerSeries.constantCoeff ℝ (G.Z weights u)=1 := by
  classical
  let q : G.Config u := ⟨∅,Finset.empty_subset _,by intro f _; simp⟩
  unfold Grid.Z
  rw [map_sum,Finset.sum_eq_single q]
  · simp [q]
  · intro b _ h
    have emp : b.val≠∅ := fun e => h (Subtype.ext e)
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    rw [map_prod,Finset.prod_eq_zero hx]
    simp [weights]
  · simp

theorem inverse_identity (u : Finset B) :
    (G.Z weights u)⁻¹*G.Z weights u=1 :=
  PowerSeries.inv_mul_cancel _ (by rw [constant_one G]; norm_num)

def jet (d : Nat) (r : ℝ) (hr : 0≤r) : WienerGas130.BoundNorm Series :=
  ⟨N d r,zero d r,nonneg d r hr,add_bound d r hr,neg d r,mul_bound d r hr⟩

-- Uniform in degree, box size, allowed sites, and location of the marked edge.
open RectGas130
abbrev radius : ℝ := 1/70
abbrev cap : ℝ := 26/25

theorem true_budget (d X Y Z : Nat) :
    WienerGas130.Budget (jet d radius (by norm_num)) (grid X Y Z) weights cap := by
  intro u a ha
  have b := RectGas130.budget X Y Z (fun _ => radius) (by intro; norm_num [radius]) u a ha
  refine le_trans (Finset.sum_le_sum ?_) b
  intro p _
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num : 0≤cap) _)
  simp only [weights,Finset.prod_const,Real.norm_eq_abs,abs_pow,
    abs_of_nonneg (show 0≤radius by norm_num)]
  exact variable_power d _ radius (by norm_num)

def defectSeries (u : Finset B) (a : B) : Series :=
  let h := (G.Z weights u)⁻¹
  let diff := 1-h*G.Z weights (u.erase a)
  diff+diff

theorem true_coefficients (d X Y Z : Nat) (u : Finset Bond) (a : Bond) :
    N d radius (defectSeries (grid X Y Z) u a)≤2/25 := by
  let g := grid X Y Z
  let h := (g.Z weights u)⁻¹
  let diff := 1-h*g.Z weights (u.erase a)
  have small : N d radius diff≤cap-1 := by
    by_cases ha : a∈u
    · exact WienerGas130.defect (jet d radius (by norm_num)) g weights cap (by norm_num)
        (true_budget d X Y Z) h u a ha (inverse_identity g u) (one d radius)
    · simp [diff,h,Finset.erase_eq_of_not_mem ha,inverse_identity,zero,cap]
      norm_num
  change N d radius (diff+diff)≤2/25
  exact (add_bound d radius (by norm_num) diff diff).trans (by dsimp [cap] at small; linarith)

theorem defect_identity (u : Finset B) (a : B) :
    defectSeries G u a * G.Z weights u =
    G.Z weights u-(2*G.Z weights (u.erase a)-G.Z weights u) := by
  let z := G.Z weights u
  let small := G.Z weights (u.erase a)
  change (1-z⁻¹*small+(1-z⁻¹*small))*z=z-(2*small-z)
  calc
    _ = 2*z-2*small*(z⁻¹*z) := by ring
    _ = _ := by rw [show z⁻¹*z=1 from inverse_identity G u]; ring

-- These identities identify the bounded series with the actual spin numerator divided
-- by the actual spin partition polynomial (the constant partition value is nonzero).
theorem shell_spin_identity (X Y Z : Nat) (root : Bool) (a : Bond) (ha : a∈sites X Y Z) :
    let S := {s : vertices X Y Z → Bool // AllShell root s}
    let Q := ∑ s : S,spinWt X Y Z weights s.val
    defectSeries (grid X Y Z) (inside X Y Z) a * Q =
      Q - ∑ s : S,observable X Y Z weights a s.val := by
  dsimp only
  simp only [observable_eq weights ha,spinWt,physical_shell,signed_shell]
  exact defect_identity _ _ _

theorem free_spin_identity (X Y Z : Nat) (a : Bond) (ha : a∈sites X Y Z) :
    let Q := ∑ s : vertices X Y Z → Bool,spinWt X Y Z weights s
    defectSeries (grid X Y Z) (sites X Y Z) a * Q =
      Q - ∑ s : vertices X Y Z → Bool,observable X Y Z weights a s := by
  dsimp only
  simp only [observable_eq weights ha,spinWt,physical,signed_free]
  rw [mul_left_comm,defect_identity]
  ring
end
end JetDisk130
