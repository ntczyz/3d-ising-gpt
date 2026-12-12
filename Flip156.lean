import Corner156
open Finset Tile148 Bridge155
open scoped BigOperators Matrix
noncomputable section
namespace Flip156

class Grid (X : Type*) where
  z : X
  mix : X → X → X
  l (x : X) : mix z x=x
  r (x : X) : mix x z=x
  inv (x y : X) : mix x (mix x y)=y

open Grid

instance : Grid Bool where
  z := false
  mix := Bool.xor
  l x := by cases x <;> rfl
  r x := by cases x <;> rfl
  inv x y := by cases x <;> cases y <;> rfl

variable {X Y : Type*} [Grid X] [Grid Y]
instance prodGrid : Grid (X × Y) where
  z := (z,z)
  mix a b := (mix a.1 b.1,mix a.2 b.2)
  l x := by simp only [l]
  r x := by simp only [r]
  inv x y := by simp only [inv]

instance funGrid {I : Type*} : Grid (I → X) where
  z := fun _ => z
  mix a b := fun i => mix (a i) (b i)
  l x := funext (fun i => l (x i))
  r x := funext (fun i => r (x i))
  inv x y := funext (fun i => inv (x i) (y i))

def Char (f : X → ℝ) := ∀ x y, f (mix x y)=f x*f y
def Lin (u : X → Y) := ∀ x y, u (mix x y)=mix (u x) (u y)

theorem Char.prod {f g : X → ℝ} (a : Char f) (b : Char g) :
    Char (fun x => f x*g x) := by
  intro x y
  dsimp only
  rw [a,b]
  ring

theorem Char.total [Fintype X] {f : X → ℝ} (a : Char f) : 0 ≤ ∑ x,f x := by
  by_cases p : ∀ x, f x=1
  · exact sum_nonneg (fun x _ => by rw [p];norm_num)
  obtain ⟨x,h⟩ := not_forall.mp p
  let e := Equiv.ofBijective (mix x) (show Function.Involutive (mix x) from inv x).bijective
  have eq : f x*(∑ y,f y)=∑ y,f y := by
    rw [mul_sum]
    exact Eq.trans (sum_congr rfl (fun y _ => (a x y).symm)) (Equiv.sum_comp e f)
  have hh : (f x-1)*(∑ y,f y)=0 := by rw [sub_mul,eq,one_mul,sub_self]
  exact le_of_eq ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h)).symm

/-- Simultaneous absolute domination in the Walsh coefficients. -/
inductive Dom : (X → ℝ) → (X → ℝ) → Prop
  | atom {f : X → ℝ} {r s : ℝ} (hf : Char f) (h : |s|≤r) :
      Dom (fun x => r*f x) (fun x => s*f x)
  | add {f g h k} (a : Dom f g) (b : Dom h k) :
      Dom (fun x => f x+h x) (fun x => g x+k x)

namespace Dom
variable {f g h k : X → ℝ}

theorem const {r s : ℝ} (h : |s|≤r) : Dom (fun _ : X => r) (fun _ => s) := by
  simpa using (atom (f:=fun _ : X => (1:ℝ)) (by intro _ _;simp) h)

theorem one : Dom (fun _ : X => 1) (fun _ => 1) := const (by norm_num)

theorem mul (a : Dom f g) (b : Dom h k) :
    Dom (fun x => f x*h x) (fun x => g x*k x) := by
  induction a with
  | @atom j r s hj p =>
    induction b with
    | @atom l v w hl q =>
      have hw : |s*w| ≤ r*v := by
        rw [abs_mul]
        exact mul_le_mul p q (abs_nonneg w) ((abs_nonneg s).trans p)
      exact (show (fun x => r*j x*(v*l x))=(fun x => r*v*(j x*l x)) by funext;ring) ▸
        (show (fun x => s*j x*(w*l x))=(fun x => s*w*(j x*l x)) by funext;ring) ▸
          atom (hj.prod hl) hw
    | add _ _ p q => simpa only [mul_add] using add p q
  | add _ _ p q => simpa only [add_mul] using add p q

theorem prod {I : Type*} (s : Finset I) (p q : X → I → ℝ)
    (a : ∀ i∈s,Dom (fun x => p x i) (fun x => q x i)) :
    Dom (fun x => ∏ i∈s,p x i) (fun x => ∏ i∈s,q x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (X:=X))
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact mul (a i (mem_insert_self _ _)) (ih (fun j hj => a _ (mem_insert_of_mem hj)))

theorem sum [Fintype Y] {p q : X × Y → ℝ} (a : Dom p q) :
    Dom (fun x => ∑ y,p (x,y)) (fun x => ∑ y,q (x,y)) := by
  induction a with
  | @atom j u v hj h =>
    have h1 : Char (fun x : X => j (x,z)) := by
      intro x y
      have t := hj (x,z) (y,z)
      change j (mix x y, mix (z:Y) z)=_ at t
      rwa [l] at t
    have h2 : Char (fun y : Y => j (z,y)) := by
      intro x y
      have t := hj (z,x) (z,y)
      change j (mix (z:X) z,mix x y)=_ at t
      rwa [l] at t
    have t (x : X) (y : Y) : j (x,y)=j (z,y)*j (x,z) := by
      have m := hj (z,y) (x,z)
      change j (mix z x,mix y z)=_ at m
      rwa [l,r] at m
    have p : |v*(∑ y : Y,j (z,y))| ≤ u*(∑ y : Y,j (z,y)) := by
      rw [abs_mul,abs_of_nonneg h2.total]
      exact mul_le_mul_of_nonneg_right h h2.total
    have expand (r : ℝ) (x : X) :
        (∑ y : Y,r*j (x,y))=r*(∑ y : Y,j (z,y))*j (x,z) := by
      rw [mul_sum,sum_mul]
      exact sum_congr rfl (fun y _ => by rw [mul_assoc,t x y])
    simp only [expand]
    exact atom h1 p
  | add _ _ p q => simpa only [sum_add_distrib] using add p q

theorem total [Fintype X] (a : Dom f g) : |∑ x,g x| ≤ ∑ x,f x := by
  induction a with
  | @atom j r s hj h =>
    rw [←mul_sum,←mul_sum,abs_mul,abs_of_nonneg hj.total]
    exact mul_le_mul_of_nonneg_right h hj.total
  | add _ _ p q =>
    rw [sum_add_distrib,sum_add_distrib]
    exact (abs_add _ _).trans (add_le_add p q)

end Dom
#print axioms Dom.mul
#print axioms Dom.sum
#print axioms Dom.total
end Flip156
