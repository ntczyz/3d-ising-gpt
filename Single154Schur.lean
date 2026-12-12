import Single154Eighth
open Tile148 Pauli149 Mirror150 Channel154 IsingPair150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

/-- Columns of (zI-A)^{-1} B. -/
def response (z : ℝ) (A B : Sq J) : Sq J := fun i j => solve A z (fun x => B x j) i

def schur (z : ℝ) (A B C D : Sq J) := D+C*response z A B

variable {z : ℝ} {A B C D : Sq J}

theorem push_response (a : Safe A z) (pa : ∀ i j,0<A i j) (B : Sq J) (v : J → ℝ) :
    gap A z (response z A B *ᵥ v) = B *ᵥ v := by
  have e (j) := a.right pa (fun i => B i j)
  have g : (z • (1:Sq J)-A)*response z A B=B := by
    ext i j
    rw [sub_mul,Matrix.smul_mul,one_mul,Matrix.sub_apply,Matrix.smul_apply]
    exact congrFun (e j) i
  conv_rhs => rw [←g,←Matrix.mulVec_mulVec]
  change z • (response z A B *ᵥ v)-A *ᵥ (response z A B *ᵥ v) = _
  rw [Matrix.sub_mulVec]
  congr 1
  generalize response z A B *ᵥ v = u
  funext i
  simp [Matrix.mulVec,Matrix.dotProduct,Matrix.one_apply]

theorem schur_positive (hz : 0<z) (a : Safe A z)
    (pa : ∀ i j,0<A i j) (pb : ∀ i j,0<B i j) (pc : ∀ i j,0<C i j) (pd : ∀ i j,0<D i j)
    (i j : J) : 0<schur z A B C D i j := by
  rw [schur,Matrix.add_apply,Matrix.mul_apply]
  exact add_pos (pd i j) (sum_pos (fun k _ =>
    mul_pos (pc i k) (a.positive pa hz (fun i => pb i j) k)) univ_nonempty)

theorem schur_reduce (a : Safe A z) (pa : ∀ i j,0<A i j) (B C D : Sq J)
    (x y u v : J → ℝ) :
    gap A z u=x+B *ᵥ v ∧ gap D z v=y+C *ᵥ u ↔
    u=solve A z x+response z A B *ᵥ v ∧
      gap (schur z A B C D) z v=y+C *ᵥ solve A z x := by
  have l : gap A z u=x+B *ᵥ v ↔ u=solve A z x+response z A B *ᵥ v := by
    have p : gap A z u = gap A z (solve A z x+response z A B *ᵥ v) ↔ u=solve A z x+response z A B *ᵥ v := (a.bij pa).1.eq_iff
    rw [map_add,a.right pa,push_response a pa] at p
    exact p
  rw [l]
  apply and_congr_right
  intro e
  rw [e,Matrix.mulVec_add]
  change z • v-D *ᵥ v=y+_ ↔ z • v-(D+C*response z A B) *ᵥ v=y+_
  rw [Matrix.add_mulVec,←Matrix.mulVec_mulVec,←sub_sub]
  simp only [sub_eq_iff_eq_add,add_assoc]

theorem schur_solve (hz : 0<z) (a : Safe A z) (sc : Safe (schur z A B C D) z)
    (pa : ∀ i j,0<A i j) (pb : ∀ i j,0<B i j) (pc : ∀ i j,0<C i j) (pd : ∀ i j,0<D i j)
    (x y u v : J → ℝ) :
    gap A z u=x+B *ᵥ v ∧ gap D z v=y+C *ᵥ u ↔
    u=solve A z x+response z A B *ᵥ v ∧
      v=solve (schur z A B C D) z (y+C *ᵥ solve A z x) := by
  have p := schur_positive hz a pa pb pc pd
  rw [schur_reduce a pa]
  apply and_congr_right
  intro _
  constructor
  · intro h
    rw [←h,sc.left p]
  intro h
  rw [h,sc.right p]

#print axioms push_response
#print axioms schur_positive
#print axioms schur_reduce
#print axioms schur_solve
end Single154
