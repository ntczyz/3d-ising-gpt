import Tower194
/-! Output dependence at a degree fixed solely by the number of input
values, algebraic gates and gate degree. -/
namespace Output194
open Grade194 Tower194 Finset
open Submodule (span)
open scoped BigOperators
noncomputable section
variable {F E I : Type*} [Field F] [Field E] [Algebra F E]

theorem rank_cap [Fintype I] {V : Submodule F E} {r : ℕ} (h : budget V r)
    (z : I → E) (inV : ∀ i,z i∈V) (ind : LinearIndependent F z) :
    Fintype.card I ≤ r := by
  classical
  obtain ⟨a,ha,s,hs,H⟩ := h
  let W := span F (s:Set E)
  let w : I → W := fun i => ⟨a*z i,H _ (inV i)⟩
  have independent : LinearIndependent F w := by
    apply LinearIndependent.of_comp W.subtype
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp ind c
    apply (mul_eq_zero.mp (show a*(∑ i,c i • z i)=0 from ?_)).resolve_left ha
    rw [mul_sum]
    simp only [mul_smul_comm]
    exact hc
  exact independent.fintype_card_le_finrank.trans
    ((finrank_span_finset_le_card (R:=F) s).trans hs)

def mon [Fintype I] (z : I → E) (N : ℕ) (r : I → Fin (N+1)) : E :=
  ∏ i, z i ^ (r i).val

theorem close {A : Grade F E} (z : I → E) (hz : ∀ i,z i ∈ A.atN 1)
    (N : ℕ) (r : I → Fin (N+1)) (s : Finset I) :
    (∏ i ∈ s,z i^(r i).val) ∈ A.atN (s.card*N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.one 0
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_not_mem hi,add_mul,one_mul,add_comm (s.card*N)]
    apply A.mul _ ih
    apply A.mono (show 1*(r i).val≤N from by rw [one_mul];exact Nat.le_of_lt_succ (r i).isLt)
    exact powers (hz i) _

def degree (d D m : ℕ) : ℕ := ((D+1)^m*(d+1)+1)^d * D^m

theorem count (d D m : ℕ) :
    let N := degree d D m
    ((D+1)^m*((d+1)*N)+1)^d * D^m < (N+1)^(d+1) := by
  intro N
  let A := (D+1)^m*(d+1)
  have h : (D+1)^m*((d+1)*N)+1 ≤ (A+1)*(N+1) := by
    rw [←mul_assoc]
    change A*N+1≤_
    rw [add_mul,mul_add,one_mul,mul_one]
    exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.succ_pos _)
  calc
    _ ≤ ((A+1)*(N+1))^d*D^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = (N+1)^d*N := by
      rw [mul_pow,mul_comm ((A+1)^d),mul_assoc]
      rfl
    _ < (N+1)^(d+1) := by
      rw [pow_succ];exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)

theorem eliminate {xs : List E} {D m : ℕ} {A : Grade F E} (H : Circuit F xs D m A)
    (z : Fin (xs.length+1) → E) (hz : ∀ i,z i ∈ A.atN 1) :
    ¬LinearIndependent F (mon z (degree xs.length D m)) := by
  let N := degree xs.length D m
  have h := growth H ((xs.length+1)*N)
  intro ind
  have cap := rank_cap h _ (fun r => by
    simpa [mon] using close z hz N r univ) ind
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at cap
  exact (not_le_of_lt (count xs.length D m)) cap

#print axioms rank_cap
#print axioms close
#print axioms count
#print axioms eliminate
end
end Output194
