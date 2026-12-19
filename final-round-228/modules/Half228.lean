import Flat228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable (L:ℕ) [NeZero L]
theorem cutEqual (S:Finset (Tor L)) : ∃e:ℕ,edges L S+2*e=6*S.card := by
  let b (v:Tor L) (d:Fin 3) : ℕ := if v∈S ∧ v+dir L d∈S then 1 else 0
  let s (v:Tor L) : ℕ := if v∈S then 1 else 0
  have a (v:Tor L) (d:Fin 3) :
      edgeCost S v (v+dir L d)+2*b v d=s v+s (v+dir L d) := by
    by_cases h : v∈S <;> by_cases k : v+dir L d∈S <;> simp [edgeCost,b,s,h,k]
  have j : ∑v,s v=S.card := by
    simp only [s,sum_boole,filter_univ_mem,Nat.cast_id]
  have e (d:Fin 3) : ∑v,s (v+dir L d)=S.card :=
    (Equiv.sum_comp (Equiv.addRight (dir L d)) s).trans j
  refine ⟨∑v,∑d,b v d,?_⟩
  rw [edgesSum,mul_sum,←sum_add_distrib]
  simp only [mul_sum,←sum_add_distrib,a]
  rw [sum_comm]
  have l (d:Fin 3) : (∑v,(s v+s (v+dir L d)))=S.card+S.card := by
    rw [sum_add_distrib,j,e]
  simp only [l,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem cutHalf (S:Finset (Tor L)) :
    2*(edges L S/2)=edges L S ∧ edges L S/2≤3*S.card := by
  obtain ⟨j,h⟩ := cutEqual L S
  omega

def pieces (p:Finset (Tor L)→Prop) [DecidablePred p] (k:ℕ) : Polynomial ℤ :=
  ∑ S:Finset (Tor L), if p S ∧ k=S.card then X^(edges L S/2) else 0
def zQ (k:ℕ) := pieces L (fun _=>True) k
def zH (k:ℕ) := pieces L (fun S=>0∈S) k

def zStep : ℕ→ℕ→Polynomial ℤ
  | 0=>fun k=>zH L (k+1)
  | m+1=>fun k=>zStep m (k+1)-zStep m 0*zQ L (k+1)

theorem piecesDegree (p:Finset (Tor L)→Prop) [DecidablePred p] (k:ℕ) :
    (pieces L p k).natDegree≤3*k := by
  apply natDegree_sum_le_of_forall_le
  intro S _
  split
  · rename_i h
    rw [natDegree_X_pow,h.2]
    exact (cutHalf L S).2
  · simp

theorem zStepDegree (m k:ℕ) : (zStep L m k).natDegree≤3*(m+k+1) := by
  induction m generalizing k with
  | zero =>
    simp only [zStep,zero_add]
    exact piecesDegree _ _ _
  | succ m ih =>
    simp only [zStep]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · have h := ih (k+1)
      omega
    · apply natDegree_mul_le.trans
      have a := ih 0
      have w : (zQ L (k+1)).natDegree≤3*(k+1) := piecesDegree _ _ _
      omega

#print axioms cutEqual
#print axioms cutHalf
#print axioms zStepDegree

end Audit228
end
