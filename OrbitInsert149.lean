import Pauli149Sector

/-! A word of local spin insertions in one half of a periodic cylinder
    is read by a return amplitude in the two-copy basis. -/
open scoped BigOperators Matrix
open Finset Tile148 Diagonal148 Pauli149
noncomputable section
namespace OrbitInsert149
variable {I : Type*} [Fintype I] [DecidableEq I]

def zeroWord : Label I := (∅,plus)
def Z (x : Label I) := word x.1 x.2

theorem fixed (x : Config I) : Tile148.flip plus x=x := by
  funext i
  simp [Tile148.flip,plus]

theorem neutral : Z (zeroWord (I:=I))=1 := by
  ext x y
  simp [zeroWord,Z,word,chi,color,fixed,Matrix.one_apply]

theorem sum_character {A : Finset I} (ha : A ≠ ∅) :
    ∑ x : Config I, chi A x = 0 := by
  let f := fun (i : I) (b : Bool) => if i ∈ A then spin b else (1:ℝ)
  have e := prod_univ_sum (fun _ : I => (univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at e
  have h (x : Config I) : chi A x = ∏ i, f i (x i) := by
    simp only [chi,color,f]
    rw [←prod_filter]
    simp
  rw [sum_congr rfl (fun x _ => h x), ←e]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ha
  exact prod_eq_zero (mem_univ i) (by norm_num [f,hi,Fintype.sum_bool,spin])

theorem trace_word (u : Label I) :
    Matrix.trace (Z u) = if u=zeroWord then (Fintype.card (Config I) : ℝ) else 0 := by
  by_cases k : u=zeroWord
  · subst u; simp [neutral]
  rw [if_neg k]
  obtain ⟨A,G⟩ := u
  by_cases e : G=plus
  · subst G
    have n : A ≠ ∅ := fun eq => k (by rw [eq]; rfl)
    simpa [Matrix.trace,Matrix.diag,Z,word,fixed] using sum_character n
  · have bad (x : Config I) : Tile148.flip G x ≠ x := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      intro he
      have h := congrFun he i
      cases a : G i <;> cases b : x i <;> simp [Tile148.flip,plus,a,b] at h hi
    simp [Matrix.trace,Matrix.diag,Z,word,bad]

def mark : List I → Label I → Label I
  | [],u => u
  | i::s,u => (toggle (mark s u).1 i,(mark s u).2)

def diagonalMark : List I → Mat I
  | [] => 1
  | i::s => Matrix.diagonal (fun x => spin (x i)) * diagonalMark s

theorem mark_action (l : List I) (u : Label I) :
    diagonalMark l * Z u = Z (mark l u) := by
  induction l with
  | nil => simp [diagonalMark,mark]
  | cons i l ih =>
    rw [diagonalMark,mul_assoc,ih]
    ext x y
    simp only [Z,word,Matrix.diagonal_mul,Matrix.of_apply,mark,chi]
    rw [toggle_color _ (fun j => spin_sq (x j))]
    split <;> simp

def marked (M : Mat I) : List (List I) → Mat I
  | [] => 1
  | a::l => M * diagonalMark a * marked M l

def propagate (M : Mat I) : List (List I) → Mat I → Mat I
  | [],X => X
  | a::l,X => propagate M l (M * (diagonalMark a * X) * M)

def path (R : Label I → Label I → ℝ) : List (List I) → Label I → ℝ
  | [],u => if u=zeroWord then 1 else 0
  | a::l,u => ∑ v, R (mark a u) v * path R l v

theorem unwind (M X : Mat I) (l : List (List I)) :
    propagate M l X = marked M l.reverse * X * M^l.length := by
  have app : ∀ (p : List (List I)) (a : List I),
      marked M (p ++ [a]) = marked M p * (M * diagonalMark a) := by
    intro p a
    induction p with
    | nil => simp [marked]
    | cons i p ih => simp [marked,ih,mul_assoc]
  induction l generalizing X with
  | nil => simp [propagate,marked]
  | cons a l ih =>
    rw [propagate,ih,List.reverse_cons,app,List.length_cons,pow_succ']
    simp only [mul_assoc]

theorem return_trace (M : Mat I) (R : Label I → Label I → ℝ)
    (step : ∀ u, M * Z u * M = ∑ v, R u v • Z v)
    (l : List (List I)) (u : Label I) :
    Matrix.trace (propagate M l (Z u)) =
      (Fintype.card (Config I) : ℝ) * path R l u := by
  induction l generalizing u with
  | nil => simp [propagate,trace_word,path, mul_ite]
  | cons a l ih =>
    rw [propagate,mark_action,step,unwind,path]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro v _
    rw [←unwind,ih,mul_left_comm]

theorem observable (M : Mat I) (R : Label I → Label I → ℝ)
    (step : ∀ u, M * Z u * M = ∑ v, R u v • Z v)
    (l : List (List I)) :
    Matrix.trace (marked M l.reverse * M^l.length) =
      (Fintype.card (Config I) : ℝ) * path R l zeroWord := by
  simpa only [unwind,neutral,mul_one] using return_trace M R step l zeroWord

theorem unmarked (M : Mat I) (m : ℕ) :
    marked M (List.replicate m []) = M^m := by
  induction m with
  | zero => simp [marked]
  | succ m ih => rw [List.replicate_succ,marked,ih,diagonalMark,mul_one,pow_succ']

theorem cylinder (M : Mat I) (R : Label I → Label I → ℝ)
    (step : ∀ u, M * Z u * M = ∑ v, R u v • Z v)
    (m : ℕ) :
    Matrix.trace (M^(m+m)) = (Fintype.card (Config I) : ℝ) *
        path R (List.replicate m []) zeroWord := by
  simpa only [List.reverse_replicate,unmarked,List.length_replicate,pow_add] using
    observable M R step (List.replicate m [])

#print axioms trace_word
#print axioms mark_action
#print axioms return_trace
#print axioms observable
#print axioms cylinder
end OrbitInsert149
