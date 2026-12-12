import Flip155Strip
open Finset Bridge155
open scoped Matrix BigOperators
noncomputable section
namespace Flip155
variable {X : Type*} {n : ℕ}

/-- Read both sides inwards. The right side is reversed in physical order. -/
def zip : {n : ℕ} → Line X n → X → Line X n → Line X (2*n+1)
  | 0,_,c,_ => fun _ => c
  | _+1,x,c,y => corn (x 0) (zip (Fin.tail x) c (Fin.tail y)) (y 0)

theorem zip_cons (x y : Line X n) (a c d : X) :
    zip (Fin.cons a x) c (Fin.cons d y)=corn a (zip x c y) d := by
  simp [zip]

theorem strip_zip (D : X → ℝ) (V : X → X → ℝ) (sym : ∀ x y,V x y=V y x)
    (b e c : X) (x y : Line X n) :
    strip D V b e (zip x c y) = strip D V b c x*D c*strip D V e c y := by
  induction n generalizing b e with
  | zero =>
    simp [zip,strip,before_zero,lastOf_zero,lastOf_succ]
    rw [sym c e]
    ring
  | succ n ih =>
    rw [←Fin.cons_self_tail x,←Fin.cons_self_tail y,zip_cons,strip_corn,ih,strip_cons,strip_cons,
      sym (y 0) e]
    ring

theorem kernel_zip (V : X → X → ℝ) (x y a d : Line X n) (c k : X) :
    (∏ i,V (zip x c y i) (zip a k d i)) =
      (∏ i,V (x i) (a i))*V c k*(∏ i,V (y i) (d i)) := by
  induction n with
  | zero => simp [zip]
  | succ n ih =>
    refine Eq.trans (prod_corn V (x 0) (y 0) (a 0) (d 0) (zip (Fin.tail x) c (Fin.tail y)) (zip (Fin.tail a) k (Fin.tail d))) ?_
    rw [ih,Fin.prod_univ_succ (f:=fun i => V (x i) (a i)),
      Fin.prod_univ_succ (f:=fun i => V (y i) (d i))]
    simp only [Fin.tail]
    ring

theorem zip_sum [Fintype X] [DecidableEq X] (f : Line X (2*n+1) → ℝ) :
    (∑ u,f u)=∑ x : Line X n,∑ c,∑ y : Line X n,f (zip x c y) := by
  induction n with
  | zero =>
    rw [line_sum]
    simp [zip]
    apply sum_congr rfl
    intro i _
    congr 1
    funext j
    rw [show j=0 by apply Fin.ext;simp]
    rfl
  | succ n ih =>
    refine Eq.trans (corn_sum (r:=2*n+1) f) ?_
    rw [line_sum]
    apply sum_congr rfl
    intro a _
    rw [ih]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro c _
    rw [line_sum,sum_comm]
    simp only [zip_cons]

theorem glow_zip [Fintype X] [DecidableEq X] (D : X → ℝ) (V : X → X → ℝ)
    (sym : ∀ x y,V x y=V y x) (b e k : X) (u v : Line X n)
    (h : Line X (2*n+1+2) → ℝ) :
    glow D V b e h (zip u k v)=
      ∑ x : Line X n,∑ c,∑ y : Line X n,
        (strip D V b c x*(∏ i,V (u i) (x i))) *
        (D c*V k c) * h (zip (Fin.cons b x) c (Fin.cons e y)) *
        (strip D V e c y*(∏ i,V (v i) (y i))) := by
  rw [glow,zip_sum]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun c _ => sum_congr rfl (fun y _ => ?_)))
  rw [strip_zip D V sym,kernel_zip,zip_cons]
  ring

#print axioms strip_zip
#print axioms kernel_zip
#print axioms zip_sum
#print axioms glow_zip
end Flip155
