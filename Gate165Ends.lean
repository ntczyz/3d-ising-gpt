import Gate165Cross
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Gate165
variable {I : Type} [Fintype I] [LinearOrder I]
variable {a b : I}

theorem at_a (h : a<b) (c : Bool) (x : State I) :
    mark a b c (turn a x)=if c then -mark a b c x else mark a b c x := by
  cases c <;> simp [mark,sign_turn,arc,mid,line,h.le]

theorem at_b (h : a<b) (c : Bool) (x : State I) :
    mark a b c (turn b x)=if c then -mark a b c x else mark a b c x := by
  cases c <;> simp [mark,sign_turn,arc,mid,line,h.le]

theorem flipL (x y : Bool) : ((!x)=y) ↔ x≠y := by cases x <;> cases y <;> decide
theorem flipR (x y : Bool) : (x=(!y)) ↔ x≠y := by cases x <;> cases y <;> decide

def cr (a b : I) (f : Tensor I) (x y : State I) := f (turn b x)*f (turn a y)

theorem left_end (h : a<b) (c : Bool) (f : Tensor I) (x y : State I) :
    residue a b c f x y a = -(if c then 1 else rel (x a) (y a))*phase a x y *
      (mark a b c x*cr a b f x y + mark a b c y*cr b a f x y) := by
  have t (z : State I) : jump a b z a= !(z a) := by simp [jump,turn,h.ne]
  simp only [residue,term,change,at_a h,jump_a,t,flipL,flipR,
    cr,phase,←pass,pre_jump,lt_irrefl,not_lt.mpr h.le,if_false]
  cases c <;> by_cases w : x a=y a <;> simp [rel,w] <;> ring

theorem right_end (h : a<b) (c : Bool) (f : Tensor I) (x y : State I) :
    residue a b c f x y b = (if c then rel (x b) (y b) else 1)*phase b x y *
      (mark a b c x*cr b a f x y + mark a b c y*cr a b f x y) := by
  have t (z : State I) : jump a b z b= !(z b) := by simp [jump,turn,h.ne']
  simp only [residue,term,change,at_b h,jump_b,t,flipL,flipR,
    cr,phase,←pass,pre_jump,lt_irrefl,h,if_true,if_false]
  cases c <;> by_cases w : x b=y b <;> simp [rel,w] <;> ring

theorem switch (A B U V : ℝ) (p : A*A=1) (q : B*B=1) :
    A*B*(A*V+B*U)=A*U+B*V := by
  calc
    _ = A*(B*B)*U+B*(A*A)*V := by ring
    _ = _ := by rw [p,q,mul_one,mul_one]

theorem ends (h : a<b) (c : Bool) (f : Tensor I) (x y : State I) :
    residue a b c f x y a+residue a b c f x y b=0 := by
  rw [left_end h,right_end h,phase_shift h c]
  have s := switch _ _ (cr a b f x y) (cr b a f x y)
    (sign_sq (arc a b c) x) (sign_sq (arc a b c) y)
  change mark a b c x * mark a b c y *
    (mark a b c x * cr b a f x y + mark a b c y * cr a b f x y) = _ at s
  have k : phase a x y * rel (x (if c then b else a)) (y (if c then b else a)) *
      mark a b c x * mark a b c y *
      (mark a b c x*cr b a f x y+mark a b c y*cr a b f x y) =
      phase a x y * rel (x (if c then b else a)) (y (if c then b else a)) *
      (mark a b c x*cr a b f x y+mark a b c y*cr b a f x y) := by
    have u := congrArg (fun z => phase a x y * rel (x (if c then b else a)) (y (if c then b else a)) * z) s
    simpa only [mark,mul_assoc] using u
  rw [mul_assoc (if c then rel (x b) (y b) else 1),k]
  cases c
  · simp only [Bool.false_eq_true,if_false];ring
  · by_cases w : x b=y b <;> simp [rel,w]

#print axioms left_end
#print axioms right_end
#print axioms ends
end Gate165
