import Flip158
open Tile148 (spin edge)
open Flip158
open scoped BigOperators Matrix
noncomputable section
namespace Flip160

/-- A true bit denotes the negative sign. -/
def had (p x : Bool) : ℝ := if p then spin x else 1

def tag (x : U) := Bool.xor (x false) (x true)
def B (a p : Bool) (x : U) : ℝ := if tag x = a then had p (x false) else 0

def stay (t : ℝ) (a b : Bool) := 1+t^2*(spin a*spin b)
def jump (t : ℝ) (a b : Bool) := t*(1+spin a*spin b)
def bond (t : ℝ) (x y : Bool) := 1+t*spin x*spin y
def both (t : ℝ) (x y : U) := bond t (x false) (y false)*bond t (x true) (y true)
def center (t : ℝ) (x : U) (m : Bool) := bond t (x false) m*bond t (x true) m

theorem tag_sign (x : U) : spin (tag x)=A x := by
  cases h : x false <;> cases d : x true <;> norm_num [tag,A,spin,h,d]
theorem B_flip (a p : Bool) (x : U) : B a (!p) x=spin (x false)*B a p x := by
  unfold B
  split
  · cases p <;> cases h : x false <;> simp [had,h,spin]
  rw [mul_zero]
theorem had_flip (p x : Bool) : had (!p) x=spin x*had p x := by
  cases p <;> cases x <;> simp [had,spin]

theorem opposite (x : U) : spin (x true)=spin (tag x)*spin (x false) := by
  rw [tag_sign,A]
  linear_combination -(spin (x true))*Pauli149.spin_sq (x false)

theorem expand (t : ℝ) (x y : U) :
    both t x y = stay t (tag x) (tag y)+
      jump t (tag x) (tag y)*(spin (x false)*spin (y false)) := by
  rw [both,bond,bond,opposite,opposite,stay,jump]
  linear_combination
    t^2*spin (tag x)*spin (tag y)*spin (y false)^2*Pauli149.spin_sq (x false) +
    t^2*spin (tag x)*spin (tag y)*Pauli149.spin_sq (y false)

theorem double (t : ℝ) (a p b q : Bool) (x y : U) :
    both t x y*(B a p x*B b q y) =
      stay t a b*(B a p x*B b q y)+jump t a b*(B a (!p) x*B b (!q) y) := by
  rw [B_flip,B_flip,expand]
  by_cases h : tag x=a
  · by_cases g : tag y=b
    · rw [h,g]
      ring
    simp [B,g]
  simp [B,h]

theorem single (t : ℝ) (a p q : Bool) (x : U) (m : Bool) :
    center t x m*(B a p x*had q m) =
      stay t a false*(B a p x*had q m)+jump t a false*(B a (!p) x*had (!q) m) := by
  have e : tag (fun _ => m)=false := by cases m <;> rfl
  have k : center t x m = stay t (tag x) false+
      jump t (tag x) false*(spin (x false)*spin m) := by
    simpa only [e] using expand t x (fun _ => m)
  rw [k,B_flip,had_flip]
  by_cases h : tag x=a
  · rw [h]
    ring
  simp [B,h]

theorem fixed (t : ℝ) (p q x y : Bool) :
    bond t x y*(had p x*had q y)=had p x*had q y+t*(had (!p) x*had (!q) y) := by
  rw [bond,had_flip,had_flip]
  ring

theorem mirror (t : ℝ) (a p : Bool) (x : U) :
    bond t (x false) (x true)*B a p x=(1+t*spin a)*B a p x := by
  by_cases h : tag x=a
  · rw [←h,tag_sign,A,bond,mul_assoc]
  simp [B,h]

theorem jump_iff (t : ℝ) (a b : Bool) : jump t a b=if a=b then 2*t else 0 := by
  cases a <;> cases b <;> simp [jump,spin] <;> ring
theorem nonneg {t : ℝ} (ht : 0≤t) (lt : t≤1) (a b : Bool) :
    0≤stay t a b ∧ 0≤jump t a b := by
  rw [jump_iff]
  cases a <;> cases b <;> simp [stay,spin,abs_of_nonneg ht,lt] <;> constructor <;> nlinarith

#print axioms double
#print axioms single
#print axioms fixed
#print axioms mirror
#print axioms nonneg
end Flip160
