import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Uniform144
open scoped BigOperators
noncomputable section

/-- Pair a physical edge flip with its reverse. -/
theorem reverse_pair {I : Type*} [Fintype I] (f : I ≃ I)
    (hf : Function.Involutive f) (x d : I → ℝ) (hd : ∀ i, d (f i) = -d i) :
    (∑ i, x i*x (f i)*Real.exp (d i)) = ∑ i, x i*x (f i)*Real.cosh (d i) := by
  have h : ∀ i, f (f i)=i := hf
  have re := f.sum_comp (fun i => x i*x (f i)*Real.exp (d i))
  simp only [h,hd] at re
  have eq : (∑ i, x i*x (f i)*Real.exp (-(d i)))=
      ∑ i, x i*x (f i)*Real.exp (d i) := by
    calc
      _ = ∑ i, x (f i)*x i*Real.exp (-(d i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := re
  have comb : ∀ i, x i*x (f i)*Real.cosh (d i) =
      (x i*x (f i)*Real.exp (d i)+x i*x (f i)*Real.exp (-(d i)))/2 := by
    intro i
    rw [Real.cosh_eq]
    ring
  simp only [comb,←Finset.sum_div,Finset.sum_add_distrib,eq]
  ring

def bit : Bool → ℝ | false => 0 | true => 1

/-- D is half the number of occupied sites. Only two flipped bits can change it. -/
theorem bond_class (τ : ℝ) (a b : Bool) :
    Real.cosh (τ/2*((bit (!a)+bit (!b)-bit a-bit b)/2)) =
      if a=b then Real.cosh (τ/2) else 1 := by
  cases a <;> cases b <;> norm_num [bit,Real.cosh_neg]

/-- A nonnegative normalized Perron vector gives an edge expectation in [0,1]. -/
theorem edge_budget {I : Type*} [Fintype I] (f : I ≃ I) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (unit : ∑ i, (x i)^2=1) :
    0 ≤ ∑ i,x i*x (f i) ∧ ∑ i,x i*x (f i) ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (hx _)),?_⟩
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show 2*(x i*x (f i)) ≤ (x i)^2+(x (f i))^2 by nlinarith [sq_nonneg (x i-x (f i))])
  rw [←Finset.mul_sum,Finset.sum_add_distrib,f.sum_comp (fun i => (x i)^2),unit] at le
  linarith

theorem cap_rate (s c h p : ℝ) (hs : 0 ≤ s) (hc : 1 ≤ c) (hh : 0 ≤ h) :
    (s/c)*(h+c*p) ≤ s*(h+p) := by
  have cp : 0<c := lt_of_lt_of_le zero_lt_one hc
  have le : s/c ≤ s := (div_le_iff cp).mpr (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hc)])
  calc
    _ = (s/c)*h+s*p := by field_simp; ring
    _ ≤ s*h+s*p := add_le_add_right (mul_le_mul_of_nonneg_right le hh) _
    _ = _ := by ring

theorem straight_rate (s c h p : ℝ) (hs : 0 ≤ s) (hc : 1 ≤ c) (hp : p ≤ 1) :
    s*(h+c*p) ≤ s*(h+p)+s*(c-1) := by
  nlinarith [mul_nonneg hs (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hp))]

/-- The two-quantum-energy XY chord, applied directly to rayleigh quotients. -/
theorem xy_chord (q₀ q₁ E₀ E₁ t : ℝ) (lo : q₀≤E₀) (hi : q₁≤E₁)
    (ht : 0≤t) (ht' : t≤1) :
    (1-t)*q₀+t*q₁ ≤ (1-t)*E₀+t*E₁ :=
  add_le_add (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hi ht)

/-- With two-step edge occupations the double commutator [D,[D,B]]
selects precisely the pair part. -/
theorem second_commutator_local (a b : Bool) :
    ((bit (!a)+bit (!b)-bit a-bit b)/2)^2 = if a=b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [bit]

/-- Fourth-order coefficient match in cosh(s δ) cosh(δ/2)=cosh(a δ+b δ³+...).
The one-dimer pressure difference is b δ²+O(δ⁴). -/
theorem dimer_correction (s a : ℝ) (ha : a^2=s^2+1/4) (an : a≠0) :
    a*(s^2/(24*a))+a^4/24=s^4/24+s^2/16+1/384 := by
  rw [show a^4=(a^2)^2 by ring,ha]
  field_simp
  ring

#print axioms reverse_pair
#print axioms bond_class
#print axioms edge_budget
#print axioms cap_rate
#print axioms xy_chord
#print axioms dimer_correction
end
end Uniform144
