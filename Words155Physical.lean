import Words155Form
import Words153Physical
open Finset Mirror150 Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Words155
variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ}

theorem gram (ht : 0<t) (x y : Config I) :
    V t x y = ∑ k,V (Real.sqrt t) x k * V (Real.sqrt t) y k := by
  change _ = (V (I:=I) (Real.sqrt t)*(V (I:=I) (Real.sqrt t))ᵀ) x y
  rw [V_symm,Words153.vertical,Real.sq_sqrt ht.le]

theorem dual (ht : 0<t) (i : Config I) :
    ∃ f : Config I → ℝ,∀ j,(∑ k,f k*V t k j)=if i=j then 1 else 0 := by
  refine ⟨V t⁻¹ i,fun j => ?_⟩
  change (V (I:=I) t⁻¹ * V (I:=I) t) i j=_
  rw [V_inverse t ht.ne',Matrix.one_apply]

theorem physical (ht : 0<t) (lt : t<1) (E : Finset (I×I)) :
    Valid (plane t E) (V t) := by
  refine ⟨?_,vertical_pos t ht lt,?_,dual ht⟩
  · intro x
    apply prod_pos
    intro e _
    have h := pair_sq x e
    have l : -1≤pair x e := by nlinarith
    linarith only [lt,mul_le_mul_of_nonneg_left l ht.le]
  · intro v p
    change (V t)ᵀ *ᵥ v=0 at p
    rw [V_symm] at p
    have e := congrArg (fun w => V (I:=I) t⁻¹ *ᵥ w) p
    dsimp only at e
    rw [Matrix.mulVec_mulVec,V_inverse t ht.ne',Matrix.one_mulVec,Matrix.mulVec_zero] at e
    exact e

#print axioms gram
#print axioms dual
#print axioms physical
end Words155

