import Flip160
open Tile148 (spin edge V)
open Flip158 Finset
open scoped BigOperators Matrix
noncomputable section
namespace Flip160

def row (a b : Bool) : U := fun i => if i then b else a

def rows : (Bool × Bool) ≃ U where
  toFun z := row z.1 z.2
  invFun x := (x false,x true)
  left_inv _ := rfl
  right_inv x := by funext i;cases i <;> rfl

theorem sum_rows (f : U → ℝ) : (∑ x,f x)=∑ a,∑ b,f (row a b) := by
  rw [←Equiv.sum_comp rows f,Fintype.sum_prod_type]
  rfl

theorem orthogonal (a p b q : Bool) :
    (∑ x,B a p x*B b q x)=if a=b ∧ p=q then 2 else 0 := by
  rw [sum_rows]
  cases a <;> cases p <;> cases b <;> cases q <;>
    norm_num [Fintype.sum_bool,B,had,tag,row,spin]

theorem had_orthogonal (p q : Bool) :
    (∑ x,had p x*had q x)=if p=q then 2 else 0 := by
  cases p <;> cases q <;> norm_num [Fintype.sum_bool,had,spin]

def diag (t : ℝ) (p : Bool) := if p then t else (1+t^2)/2
def turn (t : ℝ) (p : Bool) := if p then 0 else (1-t^2)/2

set_option maxHeartbeats 800000 in
theorem vertical (t : ℝ) (a p : Bool) (x : U) :
    (∑ y,V t x y*B a p y)=diag t p*B a p x+turn t p*B (!a) p x := by
  rw [sum_rows]
  cases h : x false <;> cases k : x true <;> cases a <;> cases p <;>
    simp [V,Matrix.of_apply,Fintype.prod_bool,edge,Fintype.sum_bool,B,had,tag,row,
      diag,turn,spin,h,k] <;> ring

theorem vertical_pos {t : ℝ} (ht : 0≤t) (lt : t≤1) (p : Bool) :
    0≤diag t p ∧ 0≤turn t p := by
  cases p
  · change 0≤(1+t^2)/2 ∧ 0≤(1-t^2)/2
    constructor <;> nlinarith
  exact ⟨ht,le_refl _⟩

theorem single_vertical (t : ℝ) (p x : Bool) :
    (∑ y,edge t x y*had p y)=(if p then t else 1)*had p x := by
  cases p <;> cases x <;> simp [Fintype.sum_bool,edge,spin,had] <;> ring

theorem flip_sign (a p : Bool) (x : U) :
    B a p (bar x)=spin p*B a p x := by
  have e : tag (bar x)=tag x := by
    cases h : x false <;> cases g : x true <;> simp [tag,bar,h,g]
  rw [B,B,e]
  split
  · cases p <;> cases f : x false <;> simp [had,bar,f,spin]
  rw [mul_zero]

def reflect (x : U) : U := fun i => x (!i)
def mirrorSign (a p : Bool) := if a then spin p else 1

theorem reflection (a p : Bool) (x : U) :
    B a p (reflect x)=mirrorSign a p*B a p x := by
  cases h : x false <;> cases g : x true <;> cases a <;> cases p <;>
    simp [B,tag,reflect,had,mirrorSign,h,g,spin]

#print axioms orthogonal
#print axioms vertical
#print axioms single_vertical
#print axioms flip_sign
#print axioms reflection
end Flip160
