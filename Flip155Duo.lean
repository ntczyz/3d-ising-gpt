import Flip155Zip
open Finset Bridge155
open scoped Matrix BigOperators
noncomputable section
namespace Flip155
variable {X : Type*} {n : ℕ}

/-- Two sides in the same inward order. There is no middle site. -/
def duo : {n : ℕ} → Line X n → Line X n → Line X (2*n)
  | 0,_,_ => Fin.elim0
  | _+1,x,y => corn (x 0) (duo (Fin.tail x) (Fin.tail y)) (y 0)

def strand (D : X → ℝ) (V : X → X → ℝ) (b : X) (x : Line X n) :=
  ∏ i,D (x i)*V (before b x i) (x i)

theorem strand_cons (D : X → ℝ) (V : X → X → ℝ) (b a : X) (x : Line X n) :
    strand D V b (Fin.cons a x)=D a*V b a*strand D V a x := by
  rw [strand,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,before_zero,before_cons,strand]

theorem duo_cons (x y : Line X n) (a d : X) :
    duo (Fin.cons a x) (Fin.cons d y)=corn a (duo x y) d := by
  simp [duo]

theorem strip_duo (D : X → ℝ) (V : X → X → ℝ) (sym : ∀ x y,V x y=V y x)
    (b e : X) (x y : Line X n) :
    strip D V b e (duo x y) = strand D V b x*V (lastOf b x) (lastOf e y)*strand D V e y := by
  induction n generalizing b e with
  | zero => simp [duo,strip,strand,lastOf_zero]
  | succ n ih =>
    rw [←Fin.cons_self_tail x,←Fin.cons_self_tail y,duo_cons,strip_corn,ih,
      strand_cons,strand_cons,lastOf_cons,lastOf_cons,sym (y 0) e]
    ring

theorem kernel_duo (V : X → X → ℝ) (x y a d : Line X n) :
    (∏ i,V (duo x y i) (duo a d i)) =
      (∏ i,V (x i) (a i))*(∏ i,V (y i) (d i)) := by
  induction n with
  | zero => simp [duo]
  | succ n ih =>
    refine Eq.trans (prod_corn V (x 0) (y 0) (a 0) (d 0) (duo (Fin.tail x) (Fin.tail y))
      (duo (Fin.tail a) (Fin.tail d))) ?_
    rw [ih,Fin.prod_univ_succ (f:=fun i => V (x i) (a i)),
      Fin.prod_univ_succ (f:=fun i => V (y i) (d i))]
    simp only [Fin.tail]
    ring

theorem duo_sum [Fintype X] [DecidableEq X] (f : Line X (2*n) → ℝ) :
    (∑ u,f u)=∑ x : Line X n,∑ y : Line X n,f (duo x y) := by
  induction n with
  | zero => simp [duo];exact congrArg f (funext (fun i => Fin.elim0 i))
  | succ n ih =>
    refine Eq.trans (corn_sum (r:=2*n) f) ?_
    rw [line_sum]
    apply sum_congr rfl
    intro a _
    rw [ih]
    apply sum_congr rfl
    intro x _
    rw [line_sum,sum_comm]
    simp only [duo_cons]

theorem glow_duo [Fintype X] [DecidableEq X] (D : X → ℝ) (V : X → X → ℝ)
    (sym : ∀ x y,V x y=V y x) (b e : X) (u v : Line X n)
    (h : Line X (2*n+2) → ℝ) :
    glow D V b e h (duo u v)=
      ∑ x : Line X n,∑ y : Line X n,
        (strand D V b x*(∏ i,V (u i) (x i))) *
        V (lastOf b x) (lastOf e y) * h (duo (Fin.cons b x) (Fin.cons e y)) *
        (strand D V e y*(∏ i,V (v i) (y i))) := by
  rw [glow,duo_sum]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  rw [strip_duo D V sym,kernel_duo,duo_cons]
  ring

#print axioms strip_duo
#print axioms kernel_duo
#print axioms duo_sum
#print axioms glow_duo
end Flip155
