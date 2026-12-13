import Speed178Map

namespace Temp186
open Finset
open scoped BigOperators
variable {R S I J : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

def Columns (s : Finset I) (A : J → I → R) : Prop :=
  ∀ c : I → R, (∀ j, (∑ i ∈ s, c i * A j i) = 0) → ∀ i ∈ s, c i = 0

theorem eliminate (s : Finset I) (A : J → I → R) (i : I) (j k : J) (c : I → R) :
    (∑ u ∈ s, c u * (A j i * A k u - A k i * A j u)) =
    A j i * (∑ u ∈ s, c u * A k u) - A k i * (∑ u ∈ s, c u * A j u) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro _ _
  ring

/-- Infinitely many rows are allowed. Evaluation at a transcendental
    real number gives an injective map from the polynomial ring. -/
theorem descent (φ : R →+* S) (inj : Function.Injective φ)
    (s : Finset I) (A : J → I → R) (h : Columns s A) :
    Columns s (fun j i => φ (A j i)) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    intro c _ i hi
    simp at hi
  | @insert i s hi ih =>
    obtain ⟨j,piv⟩ : ∃ j, A j i ≠ 0 := by
      by_contra! bad
      have zero := h (fun k => if k=i then 1 else 0)
        (by intro j; rw [sum_insert hi]; simp [bad,ite_mul,hi])
        i (mem_insert_self _ _)
      simp at zero
    let B := fun k u => A j i * A k u - A k i * A j u
    have hb : Columns s B := by
      intro c rel u hu
      let b := fun v => if v=i then -(∑ l ∈ s, c l * A j l) else A j i * c v
      have kill (k : J) : (∑ l ∈ insert i s, b l * A k l) = 0 := by
        rw [sum_insert hi]
        have same : (∑ l ∈ s, b l * A k l) = A j i * (∑ l ∈ s, c l * A k l) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro l hl
          have ne : l ≠ i := by rintro rfl; exact hi hl
          simp [b,ne,mul_assoc]
        rw [same]
        have e := rel k
        dsimp only [B] at e
        rw [eliminate] at e
        dsimp only [b,ite_true]
        rw [if_pos rfl,sub_eq_zero.mp e,neg_mul,mul_comm]
        simp
      have hu' := h b kill u (mem_insert_of_mem hu)
      have ne : u ≠ i := by rintro rfl; exact hi hu
      rw [show b u = A j i * c u by simp [b,ne]] at hu'
      exact (mul_eq_zero.mp hu').resolve_left piv
    intro c rel u hu
    have aux (k : J) : (∑ v ∈ s, c v * φ (B k v)) = 0 := by
      have e := eliminate (insert i s) (fun a b => φ (A a b)) i j k c
      rw [rel k,rel j,mul_zero,mul_zero,sub_zero,sum_insert hi] at e
      simpa only [B,map_sub,map_mul,mul_comm (φ (A k i)) (φ (A j i)),
        sub_self,mul_zero,zero_add] using e
    have kill := ih B hb c aux
    rcases mem_insert.mp hu with rfl|hu
    · have e := rel j
      rw [sum_insert hi, sum_eq_zero (fun v hv => by rw [kill v hv,zero_mul]), add_zero] at e
      exact (mul_eq_zero.mp e).resolve_right (fun z => piv (inj (z.trans (map_zero φ).symm)))
    · exact kill u hu

#print axioms eliminate
#print axioms descent
end Temp186
