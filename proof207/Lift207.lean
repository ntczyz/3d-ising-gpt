import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace Joint207
open Finset
open scoped BigOperators
noncomputable section

variable {I A E B : Type} [Fintype I] [CommRing A] [Field E] [CharZero E]
    [Field B] [Algebra (ZMod 2) B]

theorem clear_rat (c : I → ℚ) : ∃ d : ℚ, d ≠ 0 ∧ ∃ b : I → ℤ, ∀ i, d*c i = b i := by
  classical
  let N := ∏ i, (c i).den
  have hn : N ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (c i).den_ne_zero)
  have factor (i : I) : ∃ k, N = (c i).den*k :=
    dvd_prod_of_mem (fun j => (c j).den) (mem_univ i)
  choose a ha using factor
  refine ⟨(N:ℚ),by exact_mod_cast hn,fun i => (a i : ℤ)*(c i).num,?_⟩
  intro i
  rw [ha i,Nat.cast_mul,mul_comm _ (a i : ℚ),mul_assoc,Rat.den_mul_eq_num,
    Int.cast_mul,Int.cast_natCast]

theorem all_even (embed : A →+* E) (faith : Function.Injective embed)
    (red : A →+* B) (x : I → A)
    (hf : LinearIndependent (ZMod 2) (fun i => red (x i))) (c : I → ℤ)
    (h : ∑ i, (c i : E)*embed (x i) = 0) :
    ∃ b : I → ℤ, (∀ i, c i = 2*b i) ∧ ∑ i, (b i : E)*embed (x i) = 0 := by
  have hu : ∑ i, (c i : A)*x i = 0 := by
    apply faith
    simpa only [map_sum,map_mul,map_intCast,map_zero] using h
  have hr : ∑ i, (c i : ZMod 2) • red (x i) = 0 := by
    simpa only [Algebra.smul_def,map_sum,map_mul,map_intCast,map_zero] using congrArg red hu
  have hd (i : I) : (2:ℤ) ∣ c i := by
    have e := Fintype.linearIndependent_iff.mp hf _ hr i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) 2).mp e
  choose b hb using hd
  refine ⟨b,hb,?_⟩
  apply (mul_eq_zero.mp (show (2:E) * (∑ i, (b i : E)*embed (x i)) = 0 from ?_)).resolve_left
    (by norm_num)
  simpa only [hb,Int.cast_mul,Int.cast_ofNat,mul_assoc,mul_sum] using h

theorem integral_lift (embed : A →+* E) (faith : Function.Injective embed)
    (red : A →+* B) (x : I → A)
    (hf : LinearIndependent (ZMod 2) (fun i => red (x i))) :
    LinearIndependent ℚ (fun i => embed (x i)) := by
  have hi (i : I) : ∀ n, ∀ b : I → ℤ, (b i).natAbs = n →
      ∑ j, (b j : E)*embed (x j) = 0 → b i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b hn h
      by_contra nz
      obtain ⟨a,ha,he⟩ := all_even embed faith red x hf b h
      rw [ha i,Int.natAbs_mul,show Int.natAbs 2 = 2 by rfl] at hn
      have n0 := Int.natAbs_pos.mpr nz
      rw [ha i,Int.natAbs_mul,show Int.natAbs 2 = 2 by rfl] at n0
      have hz := ih (a i).natAbs (by omega) a rfl he
      exact nz ((ha i).trans (by rw [hz,mul_zero]))
  rw [Fintype.linearIndependent_iff]
  intro c h i
  obtain ⟨d,hd,b,he⟩ := clear_rat c
  have hb : ∑ j, (b j : E)*embed (x j) = 0 := by
    have g := congrArg (fun x : E => d • x) h
    simp only [smul_sum,←mul_smul,he,smul_zero] at g
    simp only [Algebra.smul_def,map_intCast] at g
    exact g
  have hz := hi i _ b rfl hb
  apply (mul_eq_zero.mp ((he i).trans (show (b i : ℚ) = 0 by rw [hz,Int.cast_zero]))).resolve_left hd

#print axioms clear_rat
#print axioms all_even
#print axioms integral_lift
end
end Joint207
