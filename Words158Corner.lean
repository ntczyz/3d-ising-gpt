import Words158Physical
import Words158Germ
open Matrix Mirror150 Finset Tile148 Pauli149 Bridge155 Corner155 Corner157 Filter
open scoped Matrix BigOperators Topology
noncomputable section
namespace Words158
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {t : ℝ}
local notation "U" => Config I

theorem child_pos (ht : 0<t) (lt : t<1) (i : I) (F : Finset (I×I)) (n : ℕ)
    (b : Bool) (x y : Half i n) : 0<child i t F n b x y := by
  have p := Bridge157.ready ht lt F
  have rr (a d : U) : 0<rest i t a d := by
    apply prod_pos
    intro j _
    cases h : a j <;> cases k : d j <;> norm_num [edge,h,k,spin] <;> linarith
  have q (a : Line (Line U (n+1)) (n+1)) :
      0<rest i t x.1.val (a 0 0)*rest i t y.1.val (a 0 0)*
        body (plane t F) (V t) x.2 y.2 a :=
    mul_pos (mul_pos (rr _ _) (rr _ _)) (mul_pos (mul_pos (p.d _)
      (prod_pos fun _ _ => mul_pos (mul_pos (p.d _) (p.v _ _)) (p.v _ _)))
      (prod_pos fun _ _ => prod_pos fun _ _ =>
        mul_pos (mul_pos (p.d _) (p.v _ _)) (p.v _ _)))
  rw [child]
  apply sum_pos'
  · intro a _
    split
    · exact (q a).le
    · exact le_rfl
  refine ⟨fun _ _ _ => b,mem_univ _,?_⟩
  rw [if_pos rfl]
  exact q (fun _ _ _ => b)

theorem pair_sym {a b x y u v : ℝ} (d : a^2-b^2≠0)
    (p : a*x+b*y=a*u+b*v) (q : b*x+a*y=b*u+a*v) : x=u ∧ y=v := by
  constructor
  · apply mul_left_cancel₀ d
    linear_combination a*p-b*q
  · apply mul_left_cancel₀ d
    linear_combination a*q-b*p

theorem child_sym (ht : 0<t) (lt : t<1) (i : I) (F : Finset (I×I)) (n : ℕ)
    (b : Bool) : (child i t F n b)ᵀ=child i t F n b := by
  have k := split_square i t F n
  rw [expand] at k
  have e (x y : Half i n ⊕ Half i n) :
      square (plane t F) (V t) (n+1) (split i n x) (split i n y)=
      square (plane t F) (V t) (n+1) (split i n y) (split i n x) := rect_swap _ _ _ _
  have g (x y : Half i n ⊕ Half i n) := congrArg
    (fun A : Sq (Half i n ⊕ Half i n) => A x y) k
  simp only [Matrix.submatrix_apply] at g
  simp only [g] at e
  have d : (((1+t)/2)^2)^2 - (((1-t)/2)^2)^2≠0 := by
    have z : (1-t)/2 < (1+t)/2 := by linarith
    have h : 0<(1-t)/2 := by linarith
    exact sub_ne_zero.mpr (pow_lt_pow_left (pow_lt_pow_left z h.le (by norm_num : (2:ℕ)≠0))
      (sq_nonneg _) (by norm_num : (2:ℕ)≠0)).ne'
  ext x y
  have a := e (.inl y) (.inl x)
  have c := e (.inr y) (.inr x)
  simp only [fromBlocks_apply₁₁,fromBlocks_apply₂₂,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,blend] at a c
  cases b
  · exact (pair_sym d a c).1
  · exact (pair_sym d a c).2

theorem corner_tau (ht : 0<t) (lt : t<1) (i : I) (F : Finset (I×I))
    (w : Line U (n+1) → ℝ) :
    let P := child i t F n false
    let Q := child i t F n true
    let X := portion i w false
    let Y := portion i w true
    ∀ᶠ z : ℝ in 𝓝 0,
      tau (square (plane t F) (V t) (n+1)) (Matrix.diagonal (fun x => z*w x)) =
      (tau P (t • z • X)*tau Q ((-t) • z • X))*
      tau (blend ((1+t)/2) ((1-t)/2) (read P (t • z • X))
        (read Q ((-t) • z • X))) (z • X+z • Y) := by
  intro P Q X Y
  have sx : Xᵀ=X := Matrix.diagonal_transpose _
  have g := germ_closed (child_pos ht lt i F n false) (child_pos ht lt i F n true)
    (child_sym ht lt i F n false) (child_sym ht lt i F n true) sx Y t
  filter_upwards [g] with z k
  have d (b : Bool) : portion i (fun x => z*w x) b=z • portion i w b := by
    ext x y
    simp [portion,Matrix.diagonal_apply,mul_ite]
  rw [split_tau i,d,d]
  exact k

#print axioms child_pos
#print axioms child_sym
#print axioms corner_tau
end Words158
