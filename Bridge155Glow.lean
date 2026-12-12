import Bridge155
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155
variable {X : Type*} {r : ℕ}

def corn (b : X) (x : Line X r) (e : X) : Line X (r+2) :=
  Fin.cons b (Fin.snoc x e)

def lastOf (b : X) (x : Line X r) := before b (Fin.snoc x b) (Fin.last r)

def strip (D : X → ℝ) (V : X → X → ℝ) (b e : X) (x : Line X r) :=
  (∏ i,D (x i)) * (∏ i,V (before b x i) (x i)) * V (lastOf b x) e

def glow [Fintype X] [DecidableEq X] (D : X → ℝ) (V : X → X → ℝ)
    (b e : X) (h : Line X (r+2) → ℝ) (u : Line X r) :=
  ∑ x : Line X r, strip D V b e x * h (corn b x e) * ∏ i, V (u i) (x i)

theorem corn_first (b e : X) (x : Line X r) : corn b x e 0=b := by
  simp [corn]

theorem corn_middle (b e : X) (x : Line X r) (i : Fin r) : corn b x e i.castSucc.succ=x i := by
  simp [corn]

theorem corn_last (b e : X) (x : Line X r) : corn b x e (Fin.last (r+1))=e := by
  change corn b x e (Fin.last r).succ=e
  rw [corn,Fin.cons_succ,Fin.snoc_last]

theorem lastOf_zero (b : X) (x : Line X 0) : lastOf b x=b := before_zero _ _

theorem lastOf_succ (b : X) (x : Line X (r+1)) : lastOf b x=x (Fin.last r) := by
  change before b (Fin.snoc x b) (Fin.last r).succ = _
  rw [before_succ,Fin.snoc_castSucc]

theorem lastOf_cons (b a : X) (x : Line X r) : lastOf b (Fin.cons a x)=lastOf a x := by
  cases r with
  | zero =>
    rw [lastOf_zero,lastOf_succ]
    exact Fin.cons_zero _ _
  | succ r =>
    rw [lastOf_succ,lastOf_succ]
    rw [show Fin.last (r+1)=(Fin.last r).succ from rfl,Fin.cons_succ]

theorem strip_cons (D : X → ℝ) (V : X → X → ℝ) (b e a : X) (x : Line X r) :
    strip D V b e (Fin.cons a x) = D a * V b a * strip D V a e x := by
  rw [strip,Fin.prod_univ_succ,Fin.prod_univ_succ,lastOf_cons]
  simp only [Fin.cons_zero,Fin.cons_succ,before_zero,before_cons,strip]
  ring

#print axioms strip_cons
end Bridge155
