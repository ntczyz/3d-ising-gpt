import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic.Ring

namespace Contact210
open Finset FiniteDimensional Submodule
open scoped BigOperators

variable {K E I : Type} [Field K] [Field E] [Algebra K E] [Fintype I]

theorem square_sum (h : (2:E)=0) (f : I → E) (s : Finset I) :
    (∑ i ∈ s, f i)^2=∑ i ∈ s,(f i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,add_sq,h,zero_mul,zero_mul,add_zero,ih]

theorem square_span (h : (2:E)=0) (W : Submodule K E) [FiniteDimensional K W]
    (b : Basis (Fin (finrank K W)) K W) {x : E} (hx : x ∈ W) :
    x^2 ∈ span K (Set.range (fun i => ((b i : W):E)^2)) := by
  let y : W := ⟨x,hx⟩
  have he : (∑ i, b.repr y i • ((b i : W):E)) = x := by
    simpa only [map_sum,map_smul] using congrArg W.subtype (b.sum_repr y)
  rw [←he,square_sum h]
  apply Submodule.sum_mem
  intro i _
  rw [show (b.repr y i • ((b i : W):E))^2 =
      (b.repr y i)^2 • (((b i : W):E)^2) by rw [Algebra.smul_def,Algebra.smul_def,mul_pow,map_pow]]
  exact Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)

theorem stable (h : (2:E)=0) (z : K) (v : I → E) (s t : I → I)
    (step : ∀ i, v i = (v (s i))^2 + z • (v (t i))^2) {x : E}
    (hx : x ∈ span K (Set.range v)) : x^2 ∈ span K (Set.range v) := by
  classical
  let W := span K (Set.range v)
  letI : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range v)
  let b := finBasis K W
  let f := fun i => ((b i : W):E)^2
  let U := span K (Set.range f)
  letI : FiniteDimensional K U := FiniteDimensional.span_of_finite K (Set.finite_range f)
  have mem (i) : (v i)^2 ∈ U := square_span h W b (subset_span ⟨i,rfl⟩)
  have inc : W ≤ U := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,step i]
    exact U.add_mem (mem _) (U.smul_mem z (mem _))
  have hd : finrank K U ≤ finrank K W := by
    simpa only [Fintype.card_fin] using (finrank_range_le_card (R:=K) f)
  have eq : W=U := eq_of_le_of_finrank_le inc hd
  change x^2 ∈ W
  rw [eq]
  exact square_span h W b hx

/-- A nontrivial additive polynomial relation of degree at most
    2^(number of states) comes from the displayed dependence. -/
theorem algebraic_output (h : (2:E)=0) (z : K) (v : I → E) (s t : I → I)
    (step : ∀ i, v i = (v (s i))^2 + z • (v (t i))^2) (i : I) :
    ¬ LinearIndependent K (fun j : Fin (Fintype.card I+1) => (v i)^(2^j.val)) := by
  classical
  let W := span K (Set.range v)
  letI : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range v)
  have mem (n : ℕ) : v i^(2^n) ∈ W := by
    induction n with
    | zero =>
      rw [pow_zero,pow_one]
      exact subset_span ⟨i,rfl⟩
    | succ n ih =>
      rw [pow_succ,pow_mul]
      exact stable h z v s t step ih
  let f : Fin (Fintype.card I+1) → W := fun j => ⟨_,mem j.val⟩
  intro he
  have ht : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff] at he ⊢
    intro c hc j
    apply he c _ j
    simpa only [map_sum,map_smul,_root_.map_zero] using congrArg W.subtype hc
  have hi := ht.fintype_card_le_finrank
  rw [Fintype.card_fin] at hi
  have le : finrank K W ≤ Fintype.card I := finrank_range_le_card (R:=K) v
  omega

#print axioms square_sum
#print axioms square_span
#print axioms stable
#print axioms algebraic_output
end Contact210
