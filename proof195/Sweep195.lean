import Euler195
/-! One common Euler polynomial cancels the rational term. Its support
uses the distinct temperature exponents only, independent of layer weights. -/
namespace Sweep195
open Finset Polynomial
open scoped BigOperators
noncomputable section
abbrev Pair := ℕ × ℕ
variable {B : Type*} [CommRing B]

def delta (p : Polynomial B) := p.comp (X-C (2:B))
def sweep (B : Type*) [CommRing B] (E : Finset Pair) : Polynomial B :=
  ∏ k ∈ E.image Prod.fst, (X-C ((k:B)+1))
def cleaned (E : Finset Pair) (P : Pair → Polynomial B) (q : Pair) :=
  (sweep B E).comp (X+C (q.1:B))*delta (P q)

theorem uncancel (p : Polynomial B) (a : B) :
    (p.comp (X-C a)).comp (X+C a)=p := by
  rw [comp_assoc,sub_comp,X_comp,C_comp,add_sub_cancel_right,comp_X]

theorem nonzero [IsDomain B] (E : Finset Pair) (P : Pair → Polynomial B)
    (q : Pair) (h : P q≠0) : cleaned E P q≠0 := by
  apply mul_ne_zero
  · have hs : sweep B E≠0 :=
      Finset.prod_ne_zero_iff.mpr (fun k _ => Polynomial.X_sub_C_ne_zero _)
    intro he
    apply hs
    have hi := congrArg (fun p : Polynomial B => p.comp (X-C (q.1:B))) he
    simpa only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,zero_comp] using hi
  · intro he
    apply h
    rw [←uncancel (P q) 2,show (P q).comp (X-C (2:B))=0 from he,zero_comp]

theorem at_one (E : Finset Pair) (P : Pair → Polynomial B) (q : Pair)
    (hq : q ∈ E) : (cleaned E P q).eval 1=0 := by
  rw [cleaned,eval_mul,eval_comp,eval_add,eval_X,eval_C,sweep,eval_prod]
  have hz : (∏ k ∈ E.image Prod.fst,
      eval (1+(q.1:B)) (X-C ((k:B)+1)))=0 := by
    apply Finset.prod_eq_zero (mem_image_of_mem Prod.fst hq)
    simp [add_comm]
  rw [hz,zero_mul]

theorem order [IsDomain B] (E : Finset Pair) (P : Pair → Polynomial B) (q : Pair) :
    (cleaned E P q).natDegree ≤ (E.image Prod.fst).card+(P q).natDegree := by
  have b : (sweep B E).natDegree ≤ (E.image Prod.fst).card := by
    unfold sweep
    apply le_trans (Polynomial.natDegree_prod_le _ _)
    simp only [natDegree_X_sub_C]
    simp
  apply le_trans (natDegree_mul_le)
  rw [delta,natDegree_comp,natDegree_comp,natDegree_X_sub_C,natDegree_X_add_C,
      mul_one,mul_one]
  exact Nat.add_le_add_right b _

#print axioms uncancel
#print axioms nonzero
#print axioms at_one
#print axioms order
end
end Sweep195
