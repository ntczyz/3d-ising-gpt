import Level36
namespace LayerLift36
open scoped BigOperators
-- On inputs supported below a level, restriction to the top level commutes
-- with every power, hence with the annihilating polynomial of the diagonal block.
theorem iterate_top {V U : Type*} (T : V → V) (B : U → U) (p : V → U) (inside : V → Prop)
    (inv : ∀ v, inside v → inside (T v)) (diag : ∀ v, inside v → p (T v)=B (p v))
    (v : V) (hv : inside v) (n : Nat) :
    inside (T^[n] v) ∧ p (T^[n] v)=B^[n] (p v) := by
  induction n with
  | zero => exact ⟨hv,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨inv _ ih.1,(diag _ ih.1).trans (congrArg B ih.2)⟩
theorem polynomial_top {R V U : Type*} [Semiring R] [AddCommMonoid V] [AddCommMonoid U]
    [Module R V] [Module R U] (T : V → V) (B : U → U) (p : V →ₗ[R] U)
    (inside : V → Prop) (inv : ∀ v, inside v → inside (T v))
    (diag : ∀ v, inside v → p (T v)=B (p v)) (v : V) (hv : inside v)
    (q : Nat → R) (d : Nat)
    (ann : ∑ i ∈ Finset.range (d+1), q i • (B^[i] (p v))=0) :
    p (∑ i ∈ Finset.range (d+1), q i • (T^[i] v))=0 := by
  rw [map_sum,←ann]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,(iterate_top T B p inside inv diag v hv i).2]
end LayerLift36
