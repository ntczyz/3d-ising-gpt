import Bridge155Glow
open Finset Bridge155
open scoped Matrix BigOperators
noncomputable section
namespace Flip155
variable {X : Type*} {r n : ℕ}

theorem snoc_cons (b e : X) (x : Line X r) :
    Fin.snoc (Fin.cons b x) e=corn b x e := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last,corn_last]
  rw [Fin.snoc_castSucc]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.cons_zero]
    exact (corn_first _ _ _).symm
  rw [Fin.cons_succ]
  exact (corn_middle _ _ _ _).symm

theorem strip_snoc (D : X → ℝ) (V : X → X → ℝ) (b e a : X) (x : Line X r) :
    strip D V b e (Fin.snoc x a) = strip D V b a x * D a * V a e := by
  induction r generalizing b with
  | zero =>
    have h : (Fin.snoc x a : Line X (0+1))=Fin.cons a x := by
      funext i
      rw [show i=Fin.last 0 by apply Fin.ext; simp,Fin.snoc_last]
      rfl
    rw [h,strip_cons]
    simp [strip,lastOf_zero,mul_comm]
  | succ r ih =>
    have h : x=Fin.cons (x 0) (Fin.tail x) := by simp
    conv_lhs => rw [h,snoc_cons,corn,strip_cons,ih]
    conv_rhs => rw [h,strip_cons]
    ring

theorem strip_corn (D : X → ℝ) (V : X → X → ℝ) (b e l r' : X) (x : Line X r) :
    strip D V b e (corn l x r') = D l*V b l*strip D V l r' x*D r'*V r' e := by
  rw [corn,strip_cons,strip_snoc]
  ring

theorem prod_corn (V : X → X → ℝ) (b e l r' : X) (x y : Line X r) :
    (∏ i,V (corn b x e i) (corn l y r' i)) =
      V b l * (∏ i,V (x i) (y i)) * V e r' := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_castSucc]
  simp only [corn,Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc,mul_assoc]

theorem corn_sum [Fintype X] [DecidableEq X] (f : Line X (r+2) → ℝ) :
    (∑ x,f x)=∑ l,∑ y : Line X r,∑ h,f (corn l y h) := by
  rw [line_sum]
  apply sum_congr rfl
  intro l _
  let sn : Line X r × X ≃ Line X (r+1) := {
    toFun := fun p => Fin.snoc p.1 p.2
    invFun := fun x => (Fin.init x,x (Fin.last r))
    left_inv := by rintro ⟨x,a⟩; simp
    right_inv := by intro x; simp }
  have h := Equiv.sum_comp sn (fun y => f (Fin.cons l y))
  rw [Fintype.sum_prod_type] at h
  exact h.symm

#print axioms strip_corn
#print axioms prod_corn
#print axioms corn_sum
end Flip155
