import Words158Split
open Matrix Mirror150 Finset Tile148 Pauli149 Bridge155 Corner155 Corner157
open scoped Matrix BigOperators
noncomputable section
namespace Words158
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "U" => Config I

abbrev Half (i : I) (n : ℕ) := {x : U // x i=false} × Line U n

def plant (i : I) (b : Bool) (x : Half i n) : Line U (n+1) :=
  Fin.cons (if b then toggle i x.1.val else x.1.val) x.2

theorem invol (i : I) (x : U) : toggle i (toggle i x)=x := by
  funext j
  by_cases h : i=j <;> simp [toggle,h]

theorem planted (i : I) (b : Bool) (x : Half i n) : plant i b x 0 i=b := by
  cases b <;> simp [plant,toggle,x.1.property]

theorem plant_inj (i : I) (b : Bool) : Function.Injective (plant (n:=n) i b) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  have k := congrArg Fin.tail h
  have z := congrFun h 0
  simp only [plant,Fin.tail_cons] at k
  simp only [plant,Fin.cons_zero] at z
  refine Prod.ext (Subtype.ext ?_) k
  cases b
  · exact z
  · exact (show Function.Involutive (toggle i) from invol i).injective z

def split (i : I) (n : ℕ) : Half i n ⊕ Half i n ≃ Line U (n+1) :=
  Equiv.ofBijective (Sum.elim (plant i false) (plant i true)) (by
    constructor
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (plant_inj i false h)
      · have a := congrArg (fun w : Line U (n+1) => w 0 i) h
        simp [planted] at a
      · have a := congrArg (fun w : Line U (n+1) => w 0 i) h
        simp [planted] at a
      · exact congrArg Sum.inr (plant_inj i true h)
    · intro w
      cases k : w 0 i with
      | false =>
        exact ⟨Sum.inl (⟨w 0,k⟩,Fin.tail w),Fin.cons_self_tail w⟩
      | true =>
        refine ⟨Sum.inr (⟨toggle i (w 0),by simp [toggle,k]⟩,Fin.tail w),?_⟩
        simp [plant,invol])

def child (i : I) (t : ℝ) (F : Finset (I×I)) (n : ℕ) (b : Bool) : Sq (Half i n) :=
  fun x y => ∑ a : Line (Line U (n+1)) (n+1), if a 0 0 i=b then
    rest i t x.1.val (a 0 0)*rest i t y.1.val (a 0 0)*
      body (plane t F) (V t) x.2 y.2 a else 0

theorem planted_v (i : I) (t : ℝ) (b : Bool) (x : Half i n) (z : U) :
    V t (if b then toggle i x.1.val else x.1.val) z =
      edge t b (z i)*rest i t x.1.val z := by
  cases b
  · simpa only [x.1.property] using head i t x.1.val z
  · simpa only [x.1.property,Bool.not_false] using switch_left i t x.1.val z

theorem planted_entry (i : I) (t : ℝ) (F : Finset (I×I)) (b c : Bool) (x y : Half i n) :
    square (plane t F) (V t) (n+1) (plant i b x) (plant i c y) =
      edge t b false*edge t c false * child i t F n false x y +
      edge t b true*edge t c true * child i t F n true x y := by
  simp only [square,rect,plant,grid_top,planted_v,child,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  cases h : a 0 0 i <;> simp only [h,ite_true,Bool.false_eq_true,ite_false,
    Bool.true_eq_false] <;> ring

theorem split_square (i : I) (t : ℝ) (F : Finset (I×I)) (n : ℕ) :
    (square (plane t F) (V t) (n+1)).submatrix (split i n) (split i n) =
    coupled ((1+t)/2) ((1-t)/2) (child i t F n false) (child i t F n true) := by
  rw [expand]
  ext (x|x) (y|y)
  all_goals
    simp only [Matrix.submatrix_apply,split,Equiv.ofBijective_apply,Sum.elim_inl,
      Sum.elim_inr,planted_entry,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,blend,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
    norm_num [edge,spin]; ring


def portion (i : I) (w : Line U (n+1) → ℝ) (b : Bool) : Sq (Half i n) :=
  Matrix.diagonal (fun x => w (plant i b x))

theorem split_tau (i : I) (t : ℝ) (F : Finset (I×I)) (w : Line U (n+1) → ℝ) :
    tau (square (plane t F) (V t) (n+1)) (Matrix.diagonal w) =
      tau (coupled ((1+t)/2) ((1-t)/2) (child i t F n false) (child i t F n true))
        (block (portion i w false) (portion i w true)) := by
  let e := split i n
  have d : Matrix.diagonal (fun x => w (e x)) =
      block (portion i w false) (portion i w true) := by
    ext (x|x) (y|y) <;> simp [block,portion,Matrix.diagonal_apply,e,split]
  rw [←split_square,←d,tau,tau,←Matrix.det_submatrix_equiv_self e]
  congr 1
  ext x y
  rw [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.one_apply,Matrix.diagonal_mul,
    Matrix.sub_apply,Matrix.one_apply,Matrix.diagonal_mul,Matrix.submatrix_apply]
  simp only [e,Equiv.apply_eq_iff_eq]

theorem diagonal_reduce (i : I) (t : ℝ) (F : Finset (I×I)) (w : Line U (n+1) → ℝ) :
    let A := child i t F n false
    let B := child i t F n true
    let X := portion i w false
    let Y := portion i w true
    tau A (t • X)≠0 → tau B ((-t) • X)≠0 →
    tau (square (plane t F) (V t) (n+1)) (Matrix.diagonal w) =
      (tau A (t • X)*tau B ((-t) • X))*
      tau (blend ((1+t)/2) ((1-t)/2) (resol A (t • X)) (resol B ((-t) • X))) (X+Y) := by
  intro A B X Y p q
  rw [split_tau i]
  exact half_order t A B X Y p q

#print axioms split_tau
#print axioms diagonal_reduce
#print axioms split
#print axioms split_square
end Words158
