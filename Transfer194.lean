import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fintype.BigOperators
/-! State merging by linear span; finite state sums have a uniform
rational linear recurrence. No generating-function convergence is needed. -/
namespace Transfer194
open Submodule (span span_le span_mono subset_span span_induction)
open Finset
open scoped BigOperators
noncomputable section
section quotient
variable {K U V B : Type*} [Field K]
   [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

def images (M : B → U →ₗ[K] V) (S : Set U) : Set V :=
   {v | ∃ b, ∃ u ∈ S, M b u = v}

theorem compress (M : B → U →ₗ[K] V) (S : Set U) :
    span K (images M (span K S : Set U))=span K (images M S) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨b,u,hu,rfl⟩
    change M b u ∈ span K (images M S)
    refine span_induction (p:=fun a => M b a ∈ span K (images M S)) hu ?_ ?_ ?_ ?_
    · exact fun x hx => subset_span ⟨b,x,hx,rfl⟩
    · change M b 0 ∈ span K (images M S)
      rw [map_zero];exact zero_mem _
    · intro x y hx hy
      rw [map_add];exact add_mem hx hy
    · intro k x hx
      rw [map_smul];exact Submodule.smul_mem _ _ hx
  · apply span_mono
    rintro v ⟨b,u,hu,rfl⟩
    exact ⟨b,u,subset_span hu,rfl⟩

theorem terminal (M : U →ₗ[K] V) (S : Set U) :
    (∀ x∈S,M x=0) ↔ (∀ x∈span K S,M x=0) := by
  constructor
  · intro h x hx
    refine span_induction (p:=fun v => M v=0) hx h (map_zero _) ?_ ?_
    · intro u v hu hv
      rw [map_add,hu,hv,add_zero]
    · intro k u hu
      rw [map_smul,hu,smul_zero]
  · intro h x hx
    exact h _ (subset_span hx)
end quotient

section graph
variable {S I : Type*} [Fintype S] [Fintype I]

def action (next : S → I → S) : (S → ℚ) →ₗ[ℚ] (S → ℚ) where
  toFun x s := ∑ i, x (next s i)
  map_add' := by intro x y;funext s;simp [sum_add_distrib]
  map_smul' := by intro c x;funext s;simp [mul_sum]

def words (next : S → I → S) (v : S → ℚ) : ℕ → S → ℚ
  | 0 => v
  | k+1 => fun s => ∑ i,words next v k (next s i)

theorem comp (T R : (S → ℚ) →ₗ[ℚ] (S → ℚ)) (w : S → ℚ) :
    (T*R) w=T (R w) := rfl

theorem power (next : S → I → S) (v : S → ℚ) (n : ℕ) :
    words next v n=(action next ^ n) v := by
  induction n with
  | zero => simp [words]
  | succ n h =>
    rw [words,pow_succ',comp,←h]
    rfl

theorem recurrent (T : (S → ℚ) →ₗ[ℚ] (S → ℚ)) (v : S → ℚ) :
    ∃ c : Fin (Fintype.card S+1) → ℚ, (∃ i,c i≠0) ∧
    ∀ n:ℕ, ∑ i,c i • ((T^(n+i.val)) v)=0 := by
  let w := fun i : Fin (Fintype.card S+1) => (T^i.val) v
  have dep : ¬LinearIndependent ℚ w := by
    intro h
    have t := h.fintype_card_le_finrank
    rw [Fintype.card_fin,FiniteDimensional.finrank_pi_fintype] at t
    simp at t
  obtain ⟨c,hc,ne⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨c,ne,fun n => ?_⟩
  have f := congrArg (fun u => (T^n) u) hc
  simp only [map_sum,map_smul,map_zero,w] at f
  simp only [pow_add,comp]
  exact f

theorem uniform (next : S → I → S) (v : S → ℚ) :
    ∃ c : Fin (Fintype.card S+1) → ℚ, (∃ i,c i≠0) ∧
    ∀ (n:ℕ) (s:S), ∑ i,c i * words next v (n+i.val) s=0 := by
  obtain ⟨c,hc,h⟩ := recurrent (action next) v
  refine ⟨c,hc,fun n s => ?_⟩
  have z := congrFun (h n) s
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at z
  simpa only [power] using z
end graph
#print axioms compress
#print axioms terminal
#print axioms power
#print axioms recurrent
#print axioms uniform
end
end Transfer194
