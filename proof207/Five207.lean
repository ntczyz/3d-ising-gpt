import Jets207
import Primitive207

namespace Joint207
open Finset Cubic206 Grade194
open scoped BigOperators
noncomputable section

variable {E : Type} [Field E] [CharZero E]

/-- X false is F, X true is 2(P-log 2). The maps are coefficient
    extraction in degrees 2 and 4. -/
theorem initial (x : Bool → E) (c2 c4 : E →ₗ[ℚ] ℚ)
    (hf : c2 (x false) = 0) (hp : c2 (x true) ≠ 0)
    (hg : c4 (x false) ≠ 0) (a : Bool → ℤ)
    (h : (∑ i, (a i:E) * x i) = 0) : ∀ i, a i = 0 := by
  simp only [Fintype.sum_bool,←zsmul_eq_mul] at h
  have e := congrArg c2 h
  simp only [map_add,map_zsmul,map_zero,hf,smul_zero,add_zero,zero_add] at e
  rw [zsmul_eq_mul] at e
  have ht : a true = 0 := by exact_mod_cast (mul_eq_zero.mp e).resolve_right hp
  have e' := congrArg c4 h
  simp only [map_add,map_zsmul,map_zero,ht,zero_smul,add_zero,zero_add] at e'
  rw [zsmul_eq_mul] at e'
  have hl : a false = 0 := by exact_mod_cast (mul_eq_zero.mp e').resolve_right hg
  intro i
  cases i <;> assumption

structure Logs (f : Flow E) where
  field : Subfield E
  x : Bool → E
  c2 : E →ₗ[ℚ] ℚ
  c4 : E →ₗ[ℚ] ℚ
  first : c2 (x false) = 0
  second : c2 (x true) ≠ 0
  fourth : c4 (x false) ≠ 0
  closed : ∀ t ∈ field, f.d t ∈ field
  rat : ∀ q : ℚ, (q:E) ∈ field
  const : ∀ a, f.d a = 0 → ∃ q : ℚ, a = (q:E)
  inside : ∀ i, f.d (x i) ∈ field
  escape : ∀ a : Bool → ℤ, (∑ i, (a i:E) * x i) ∈ field →
    (∑ i, (a i:E) * x i) = 0

theorem Logs.free {f : Flow E} (X : Logs f) (n : ℕ) :
    LinearIndependent X.field (fun i : Bool → Fin (n+1) => ∏ j, X.x j ^ (i j).val) :=
  primitive_independent f X.field X.x X.closed X.rat X.const X.inside
    (fun a h => initial X.x X.c2 X.c4 X.first X.second X.fourth a (X.escape a h)) n

variable {K R S A : Type} [Field K] [Field R] [Algebra K R]
    [Field S] [CommRing A] [Algebra R S]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) R] [Algebra (ZMod 2) S]
    [IsScalarTower (ZMod 2) K R] [IsScalarTower (ZMod 2) R S]
    {T : Tower K R} {L : Link T} {J : Germ E}

def jet_eval (J : Germ E) (n : ℕ) (c : ℕ → ℕ → ℕ → E) :=
  ∑ i ∈ range (n+1), (∑ j ∈ range (n+1),
    (∑ k ∈ range (n+1), c i j k*J.G^k)*J.v^j)*J.q^i

/-- Attach any number of independent primitive monomials. The coefficient
    ring of the remaining polynomial is the original Q[z]. -/
theorem combine {I : Type} [Fintype I] (M : Bridge L J A S) (B : Subfield E)
    (hg : J.G ∈ B) (hv : J.v ∈ B) (hq : J.q ∈ B)
    (u : I → E) (hu : LinearIndependent B u) (n : ℕ) (c : I → ℕ → ℕ → ℕ → E)
    (hc : ∀ t, ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n,
      c t i j k ∈ (base ℚ [J.z]).atN n ∧ c t i j k ∈ B)
    (he : ∑ t, jet_eval J n (c t)*u t = 0) :
    ∀ t, ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, c t i j k = 0 := by
  have mem (t) : jet_eval J n (c t) ∈ B := by
    apply B.sum_mem
    intro i hi
    refine B.mul_mem (B.sum_mem (fun j hj => ?_)) (B.pow_mem hq _)
    refine B.mul_mem (B.sum_mem (fun k hk => ?_)) (B.pow_mem hv _)
    have e := hc t i (Nat.le_of_lt_succ (mem_range.mp hi)) j
      (Nat.le_of_lt_succ (mem_range.mp hj)) k (Nat.le_of_lt_succ (mem_range.mp hk))
    exact B.mul_mem e.2 (B.pow_mem hg _)
  intro t
  have e := Fintype.linearIndependent_iff.mp hu
    (fun i => (⟨jet_eval J n (c i),mem i⟩:B)) he t
  exact independent_jets M n (c t) (fun i hi j hj k hk => (hc t i hi j hj k hk).1)
    (congrArg Subtype.val e)

theorem joint_five (M : Bridge L J A S) (X : Logs J.f)
    (hg : J.G ∈ X.field) (n : ℕ)
    (c : (Bool → Fin (n+1)) → ℕ → ℕ → ℕ → E)
    (hc : ∀ t, ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n,
      c t i j k ∈ (base ℚ [J.z]).atN n ∧ c t i j k ∈ X.field)
    (he : ∑ t, jet_eval J n (c t)*(∏ j, X.x j^(t j).val) = 0) :
    ∀ t, ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, c t i j k = 0 := by
  have hv := X.closed _ hg
  rw [J.dG] at hv
  have hq := X.closed _ hv
  rw [J.dv] at hq
  exact combine M X.field hg hv hq _ (X.free n) n c hc he

#print axioms initial
#print axioms Logs.free
#print axioms combine
#print axioms joint_five
end
end Joint207
