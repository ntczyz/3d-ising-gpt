import Corner158Slice
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Corner157
open scoped Matrix BigOperators
noncomputable section
namespace Corner158Slice
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {t : ℝ}
local notation "U" => Config I
local notation "L" => Line (Config I)

theorem inverse_kernel (ht : t≠0) (n : ℕ) :
    kernel (V (I:=I) t⁻¹) n * kernel (V t) n=1 := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [kernel,←prod_mul_distrib]
  have f := prod_univ_sum (fun _ : Fin n => (univ : Finset U))
    (fun i x => V t⁻¹ (u i) x * V t x (v i))
  rw [Fintype.piFinset_univ] at f
  rw [←f]
  have g (i : Fin n) : (∑ x,V t⁻¹ (u i) x * V t x (v i)) =
      if u i=v i then 1 else 0 := by
    change (V (I:=I) t⁻¹*V t : Sq U) (u i) (v i)=_
    rw [V_inverse t ht,Matrix.one_apply]
  simp only [g,Matrix.one_apply]
  by_cases e : u=v
  · simp [e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  rw [if_neg e]
  exact prod_eq_zero (mem_univ i) (if_neg hi)

def undo (t : ℝ) (F : Finset (I×I)) (x y : U) (S : Sq (L n)) : Sq (L n) :=
  let T := kernel (V t⁻¹) n
  fun u v => (T*S*Tᵀ : Sq (L n)) u v / mask t F x y n u v

theorem undo_ok (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (x y : U) (C : Sq (L n)) :
    undo t F x y (Bridge157.cut (evolve t F C) x y)=C := by
  rw [cut_formula]
  let B := kernel (V (I:=I) t) n
  let T := kernel (V (I:=I) t⁻¹) n
  have k (A : Sq (L n)) : T*(B*A*Bᵀ)*Tᵀ=A := by
    have u : T*B=1 := inverse_kernel ht.ne' n
    rw [←mul_assoc,←mul_assoc,u,one_mul,mul_assoc,←Matrix.transpose_mul,u,
      Matrix.transpose_one,mul_one]
  ext u v
  change (T*(B*times (mask t F x y n) C*Bᵀ)*Tᵀ : Sq (L n)) u v/mask t F x y n u v = _
  rw [k,times,mul_div_cancel_left₀ _ (mask_pos ht lt _ _ _ _ _).ne']

theorem one_block (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (x y : U) (n : ℕ) :
    let M := square (Pauli149.plane t F) (V t) (n+1)
    evolve t F (undo t F x y (Bridge157.cut M x y)) = M := by
  let C := square (Pauli149.plane t F) (V t) n
  have k : square (Pauli149.plane t F) (V t) (n+1)=evolve t F C := grow_square _ _ _
  dsimp only
  rw [k,undo_ok ht lt]

#print axioms inverse_kernel
#print axioms undo_ok
#print axioms one_block
end Corner158Slice
