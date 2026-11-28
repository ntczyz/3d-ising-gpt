import RationalDistance105
import FieldRank105
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
namespace Cayley105
open BigOperators Matrix FieldRank105 FreeState105
noncomputable section
variable {F : Type*} [Field F]

def observe {m : ℕ} (a b : Fin m → F) : Matrix (Fin m) (Fin m) F →ₗ[F] F where
  toFun M := dotProduct a (M.mulVec b)
  map_add' _ _ := by simp [Matrix.add_mulVec,dotProduct_add]
  map_smul' _ _ := by simp [Matrix.smul_mulVec_assoc,dotProduct_smul]

theorem recurrence {m : ℕ} (T : Matrix (Fin m) (Fin m) F) (a b : Fin m → F) (n : ℕ) :
    prop m T a b (n+m)=∑ i : Fin m,-(T.charpoly.coeff i.val)*prop m T a b (n+i.val) := by
  have ch := T.aeval_self_charpoly
  have deg : T.charpoly.natDegree=m := by simp [Matrix.charpoly_natDegree_eq_dim]
  have mon : T.charpoly.coeff m=1 := by simpa only [deg] using (show T.charpoly.coeff T.charpoly.natDegree=1 from T.charpoly_monic)
  rw [Polynomial.aeval_eq_sum_range,deg,Finset.sum_range_succ,mon,one_smul] at ch
  have eq := congrArg (observe (Matrix.vecMul a (T^n)) b) ch
  simp only [_root_.map_add,map_sum,_root_.map_smul,_root_.map_zero] at eq
  have shift (i : ℕ) : observe (Matrix.vecMul a (T^n)) b (T^i)=prop m T a b (n+i) := by
    unfold prop
    rw [pow_add,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
    rfl
  simp only [shift,smul_eq_mul] at eq
  rw [Fin.sum_univ_eq_sum_range (fun i => -(T.charpoly.coeff i)*prop m T a b (n+i))]
  simp only [neg_mul,Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right eq

theorem tail (m : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
    ∀ (F : Type*) [Field F] [Algebra ℝ F],
    ¬ ∃ (B : ℕ) (T : Matrix (Fin (m+1)) (Fin (m+1)) F) (a b : Fin (m+1) → F),
      ∀ n,algebraMap ℝ F (correlation K (B+n))=prop (m+1) T a b n := by
  obtain ⟨ε,hε,old⟩ := AxialPSD105.over_fields m
  refine ⟨ε,hε,fun K hK hεK F _ _ h => ?_⟩
  obtain ⟨B,T,a,b,h⟩ := h
  apply old K hK hεK F
  refine ⟨B,fun i => -(T.charpoly.coeff i.val),fun k hk => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa only [Nat.add_assoc,h] using recurrence T a b n

end
end Cayley105
#print axioms Cayley105.tail


