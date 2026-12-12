import OrbitInsert149

/-! A right-hand insertion differs by a sign. Subtraction *selects*
    paths with that sign, without taking differences of numerical sums. -/
open scoped BigOperators Matrix
open Finset Tile148 Diagonal148 Pauli149
noncomputable section
namespace OrbitInsert149
variable {I : Type*} [Fintype I] [DecidableEq I]

def phase : List I → Config I → ℝ
  | [],_ => 1
  | i::s,G => spin (G i)*phase s G

theorem dichotomy (a : List I) (G : Config I) :
    phase a G = 1 ∨ phase a G = -1 := by
  induction a with
  | nil => exact .inl rfl
  | cons i a ih =>
    rcases ih with e|e <;> cases v : G i <;> norm_num [phase,e,v,spin]

theorem at_site (i : I) (u : Label I) :
    Z u * Matrix.diagonal (fun x => spin (x i)) =
      spin (u.2 i) • (Matrix.diagonal (fun x => spin (x i)) * Z u) := by
  ext x y
  simp only [Matrix.mul_diagonal,Matrix.smul_apply,Matrix.diagonal_mul,Z,word,Matrix.of_apply,
    smul_eq_mul]
  split
  · rename_i e
    rw [←e, spin_flipped]
    ring
  · ring

theorem slide (l : List I) (u : Label I) :
    Z u * diagonalMark l = phase l u.2 • (diagonalMark l * Z u) := by
  induction l with
  | nil => simp [diagonalMark,phase]
  | cons i l ih =>
    rw [diagonalMark,←mul_assoc,at_site,Matrix.smul_mul,mul_assoc,ih,
      Matrix.mul_smul,smul_smul,phase,mul_assoc]

theorem right_mark (a : List I) (u : Label I) :
    Z u * diagonalMark a = phase a u.2 • Z (mark a u) := by
  rw [slide,mark_action]

theorem double_mark (a b : List I) (u : Label I) :
    diagonalMark a * Z u * diagonalMark b = phase b u.2 • Z (mark a (mark b u)) := by
  rw [mul_assoc,right_mark,Matrix.mul_smul,mark_action]

theorem commutator (a : List I) (u : Label I) :
    diagonalMark a * Z u - Z u * diagonalMark a =
      (if phase a u.2 = -1 then (2:ℝ) else 0) • Z (mark a u) := by
  rw [right_mark,mark_action,←one_smul ℝ (Z (mark a u))]
  simp only [one_smul]
  have h : (if phase a u.2 = -1 then (2:ℝ) else 0) = 1-phase a u.2 := by
    rcases dichotomy a u.2 with e|e <;> norm_num [e]
  rw [h,sub_smul,one_smul]

def travel (M : Mat I) : List (List I × List I) → Mat I → Mat I
  | [],X => X
  | (a,b)::l,X => travel M l (M * (diagonalMark a * X * diagonalMark b) * M)

def signedPath (R : Label I → Label I → ℝ) :
    List (List I × List I) → Label I → ℝ
  | [],u => if u=zeroWord then 1 else 0
  | (a,b)::l,u => phase b u.2 * ∑ v, R (mark a (mark b u)) v * signedPath R l v

theorem diag_symm (a : List I) : (diagonalMark a)ᵀ=diagonalMark a := by
  induction a with
  | nil => simp [diagonalMark]
  | cons i a ih =>
    rw [diagonalMark,Matrix.transpose_mul,Matrix.diagonal_transpose,ih]
    have d : ∀ b : List I, ∃ f : Config I → ℝ, diagonalMark b = Matrix.diagonal f := by
      intro b
      induction b with
      | nil => exact ⟨fun _ => 1, by simp [diagonalMark]⟩
      | cons j b h =>
        obtain ⟨g,hg⟩ := h
        exact ⟨_,by rw [diagonalMark,hg,Matrix.diagonal_mul_diagonal]⟩
    obtain ⟨f,hf⟩ := d a
    rw [hf,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext x
    exact mul_comm (f x) (spin (x i))

theorem open_marks (M X : Mat I) (symm : Mᵀ=M) (l : List (List I × List I)) :
    travel M l X =
      marked M (l.map Prod.fst).reverse * X * (marked M (l.map Prod.snd).reverse)ᵀ := by
  have app : ∀ (p : List (List I)) (a : List I),
      marked M (p ++ [a]) = marked M p * (M * diagonalMark a) := by
    intro p a
    induction p with
    | nil => simp [marked]
    | cons i p ih => simp [marked,ih,mul_assoc]
  induction l generalizing X with
  | nil => simp [travel,marked]
  | cons a l ih =>
    rcases a with ⟨a,b⟩
    simp only [travel,ih,List.map_cons,List.reverse_cons,app,Matrix.transpose_mul,
      diag_symm,symm,mul_assoc]

theorem signed_trace (M : Mat I) (symm : Mᵀ=M) (R : Label I → Label I → ℝ)
    (step : ∀ u, M * Z u * M = ∑ v, R u v • Z v)
    (l : List (List I × List I)) (u : Label I) :
    Matrix.trace (travel M l (Z u)) =
      (Fintype.card (Config I) : ℝ) * signedPath R l u := by
  induction l generalizing u with
  | nil => simp [travel,trace_word,signedPath,mul_ite]
  | cons a l ih =>
    rcases a with ⟨a,b⟩
    rw [travel,double_mark,Matrix.mul_smul,Matrix.smul_mul,step,
        open_marks M _ symm,signedPath]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro v _
    rw [←open_marks M _ symm,ih]
    ring

theorem mixed_observable (M : Mat I) (symm : Mᵀ=M) (R : Label I → Label I → ℝ)
    (step : ∀ u, M * Z u * M = ∑ v, R u v • Z v)
    (l : List (List I × List I)) :
    Matrix.trace (marked M (l.map Prod.fst).reverse * (marked M (l.map Prod.snd).reverse)ᵀ)
       = (Fintype.card (Config I) : ℝ) * signedPath R l zeroWord := by
  simpa only [open_marks M _ symm,neutral,mul_one] using signed_trace M symm R step l zeroWord

#print axioms double_mark
#print axioms commutator
#print axioms signed_trace
#print axioms mixed_observable
end OrbitInsert149
