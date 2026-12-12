import Seed154
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155

abbrev Line (X : Type*) (n : ℕ) := Fin n → X
variable {X : Type*} {m n : ℕ}

def before (u : X) (a : Line X n) (i : Fin n) :=
  if _h : i.val=0 then u else a ⟨i.val-1,by omega⟩

def row (D : X → ℝ) (V : X → X → ℝ) (u : Line X m) (v : X) (a : Line X m) :=
  ∏ j, D (a j) * V (u j) (a j) * V (before v a j) (a j)

def grid (D : X → ℝ) (V : X → X → ℝ) (u : Line X m) (v : Line X n)
    (a : Line (Line X m) n) :=
  ∏ i, ∏ j, D (a i j) * V (before u a i j) (a i j) * V (before (v i) (a i) j) (a i j)

def rect [Fintype X] [DecidableEq X] (D : X → ℝ) (V : X → X → ℝ)
    (u : Line X m) (v : Line X n) :=
  ∑ a, grid D V u v a

def square [Fintype X] [DecidableEq X] (D : X → ℝ) (V : X → X → ℝ) (n : ℕ) :
    Sq (Line X n) := fun u v => rect D V u v

theorem before_zero (u : X) (a : Line X (n+1)) : before u a 0 = u := by
  simp [before]

theorem before_succ (u : X) (a : Line X (n+1)) (i : Fin n) :
    before u a i.succ = a i.castSucc := by
  simp [before]
  rfl

theorem before_cons (u x : X) (a : Line X n) (i : Fin n) :
    before u (Fin.cons x a) i.succ = before x a i := by
  rw [before_succ]
  by_cases h : i.val=0
  · rw [before,dif_pos h,show i.castSucc=0 from Fin.ext h,Fin.cons_zero]
  · rw [before,dif_neg h,show i.castSucc=(⟨i.val-1,by omega⟩ : Fin n).succ from
      Fin.ext (by simp; omega),Fin.cons_succ]

theorem grid_cons (D : X → ℝ) (V : X → X → ℝ) (u : Line X m) (v : Line X (n+1))
    (x : Line X m) (a : Line (Line X m) n) :
    grid D V u v (Fin.cons x a) = row D V u (v 0) x * grid D V x (Fin.tail v) a := by
  rw [grid,Fin.prod_univ_succ]
  simp only [before_zero,Fin.cons_zero,before_cons,Fin.cons_succ]
  rfl

def split (X : Type*) (n : ℕ) : X × Line X n ≃ Line X (n+1) where
  toFun z := Fin.cons z.1 z.2
  invFun a := (a 0,Fin.tail a)
  left_inv := by intro z; simp
  right_inv := by intro a; simp

theorem line_sum [Fintype X] [DecidableEq X] (f : Line X (n+1) → ℝ) :
    ∑ a, f a = ∑ x, ∑ b : Line X n, f (Fin.cons x b) := by
  have e := Equiv.sum_comp (split X n) f
  rw [Fintype.sum_prod_type] at e
  exact e.symm

theorem rect_cons [Fintype X] [DecidableEq X] (D : X → ℝ) (V : X → X → ℝ)
    (u : Line X m) (v : Line X (n+1)) :
    rect D V u v = ∑ x, row D V u (v 0) x * rect D V x (Fin.tail v) := by
  rw [rect,line_sum]
  simp only [grid_cons,rect,mul_sum]

theorem rect_zero [Fintype X] [DecidableEq X] (D : X → ℝ) (V : X → X → ℝ)
    (u : Line X m) (v : Line X 0) : rect D V u v = 1 := by
  simp [rect,grid]

#print axioms grid_cons
#print axioms rect_cons
#print axioms rect_zero
end Bridge155
