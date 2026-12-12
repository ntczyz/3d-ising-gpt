import Mirror149Survival
open scoped BigOperators Matrix
namespace Mirror149
open Finset Tile148 Diagonal148 Pauli149
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem through (S : Finset I) (i : I) (L : List (I × I)) :
    fire (toggle S i) L = toggle (fire S L) i := by
  induction L generalizing S with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨j,k⟩
    rw [fire,fire,swap_order S i j,swap_order (toggle S j) i k,ih]

theorem fire_twice (S : Finset I) (L : List (I × I)) :
    fire (fire S L) L=S := by
  induction L generalizing S with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨j,k⟩
    rw [fire,fire,through,through,←through,←through]
    simp only [through,ih,swap_order S j k,toggled]

theorem h_iff (x y : Label I) (A : Finset (I × I)) :
    hNext x A=y ↔ hNext y A=x := by
  constructor
  · rintro rfl
    simp [hNext,fire_twice]
  · rintro rfl
    simp [hNext,fire_twice]

theorem v_iff (x y : Label I) (B : Finset I) :
    vNext x B=y ↔ vNext y B=x := by
  have h (G : Config I) : turn (turn G B) B=G := by
    funext i
    by_cases hi : i ∈ B <;> simp [turn,hi]
  constructor <;> rintro rfl <;> simp [vNext,h]

theorem h_symm (q : ℝ) (E : Finset (I × I)) : (hKernel q E)ᵀ=hKernel q E := by
  ext x y
  simp only [Matrix.transpose_apply,hKernel,Matrix.of_apply]
  by_cases h : x.2=y.2
  · rw [h]
    exact sum_congr rfl (fun A _ => if_congr (h_iff y x A) rfl rfl)
  · have a (A : Finset (I × I)) : hNext x A ≠ y :=
      fun k => by have hh := congrArg Prod.snd k; exact h hh
    have b (A : Finset (I × I)) : hNext y A ≠ x :=
      fun k => by have hh := congrArg Prod.snd k.symm; exact h hh
    simp [a,b]

theorem v_symm (t : ℝ) : (vKernel (I:=I) t)ᵀ=vKernel t := by
  ext x y
  simp only [Matrix.transpose_apply,vKernel,Matrix.of_apply]
  by_cases h : x.1=y.1
  · rw [h]
    exact sum_congr rfl (fun A _ => if_congr (v_iff y x A) rfl rfl)
  · have a (A : Finset I) : vNext x A ≠ y :=
      fun k => by have hh := congrArg Prod.fst k; exact h hh
    have b (A : Finset I) : vNext y A ≠ x :=
      fun k => by have hh := congrArg Prod.fst k.symm; exact h hh
    simp [a,b]

theorem symmetric (t q : ℝ) (E : Finset (I × I)) : (P t q E)ᵀ=P t q E := by
  simp only [P,killH,Matrix.transpose_smul,Matrix.transpose_mul,v_symm,h_symm,mul_assoc]

theorem survive_zero (K : Kernel I) (x : Label I) : survive K 0 x=1 := by
  simp [survive,Matrix.one_apply]

-- Collision of two independent killed walks on the same labels.
theorem collision (t q : ℝ) (E : Finset (I × I)) (m n : ℕ) (x y : Label I) :
    (P t q E ^ (m+n)) x y = ∑ z, (P t q E ^ m) x z * (P t q E ^ n) y z := by
  have h : (P t q E ^ n)ᵀ=P t q E ^ n := by rw [Matrix.transpose_pow,symmetric]
  rw [pow_add,Matrix.mul_apply]
  exact sum_congr rfl (fun z _ => congrArg (fun a => (P t q E ^ m) x z * a)
    (show (P t q E ^ n) z y = (P t q E ^ n) y z from
       congrArg (fun M : Kernel I => M y z) h))

#print axioms h_symm
#print axioms v_symm
#print axioms symmetric
#print axioms collision
end
end Mirror149
