import Bridge156Read
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156 Real
open scoped BigOperators Matrix
noncomputable section
namespace Bridge157
variable {X : Type*} {n : ℕ}

def blocks [DecidableEq X] (H : X → Sq (Line X n)) : Sq (Line X (n+1)) :=
  fun u v => if u 0=v 0 then H (u 0) (Fin.tail u) (Fin.tail v) else 0

variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ} {F : Finset (I×I)}
local notation "U" => Config I

structure Ready (t : ℝ) (F : Finset (I×I)) : Prop where
  d : ∀ x, 0 < plane t F x
  v : ∀ x y : U, 0 < V t x y

theorem ready (ht : 0<t) (lt : t<1) (F : Finset (I×I)) : Ready t F := by
  constructor
  · intro x
    apply prod_pos
    intro e _
    cases h : x e.1 <;> cases k : x e.2 <;> norm_num [pair,h,k,spin] <;> linarith
  · intro x y
    apply prod_pos
    intro i _
    cases h : x i <;> cases k : y i <;> norm_num [edge,h,k,spin] <;> linarith

theorem thermal (K : ℝ) (F : Finset (I×I)) : Ready (tanh K) F := by
  have := cosh_pos K
  constructor
  · intro x
    have h : 0 < Bridge156.within K F x := prod_pos fun _ _ => exp_pos _
    rw [Bridge156.within_eq] at h
    exact pos_of_mul_pos_right h (by positivity)
  · intro x y
    have h : 0 < Bridge156.across K x y := prod_pos fun _ _ => exp_pos _
    rw [Bridge156.across_eq] at h
    exact pos_of_mul_pos_right h (by positivity)

theorem Ready.w (h : Ready t F) (c : U) (x : Line U n) :
    0 < wire (plane t F) (V t) c x :=
  prod_pos fun _ _ => mul_pos (h.d _) (h.v _ _)

def L (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) : Sq (Line U n) :=
  Matrix.diagonal fun u => sqrt (wire (plane t F) (V t) c u)

def S (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) :=
  L t F c n * square (plane t F) (V t) n * L t F c n

def Y (t : ℝ) (F : Finset (I×I)) (n : ℕ) : Sq (Line U (n+1)) :=
  Matrix.diagonal fun u => sqrt (plane t F (u 0)) *
    sqrt (wire (plane t F) (V t) (u 0) (Fin.tail u))

def P (t : ℝ) (c : U) (n : ℕ) : Sq (Line U (n+1)) :=
  Matrix.diagonal fun u => sqrt (V t c (u 0))

def G (t : ℝ) (F : Finset (I×I)) (n : ℕ) :=
  Y t F n * kernel (V t) (n+1) * Y t F n

def A (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) :=
  P t c n * G t F n

def quarter (t : ℝ) (F : Finset (I×I)) (c : U) := sqrt (sqrt (plane t F c))

def Q (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) :=
  quarter t F c • S t F c n

theorem wire_head (c : U) (u : Line U (n+1)) :
    wire (plane t F) (V t) c u =
      plane t F (u 0) * V t c (u 0) * wire (plane t F) (V t) (u 0) (Fin.tail u) := by
  rw [wire,Fin.prod_univ_succ,before_zero]
  simp only [before_succ,wire,Fin.tail]
  have h (i : Fin n) : before (u 0) (Fin.tail u) i=u i.castSucc := by
    have e := before_cons c (u 0) (Fin.tail u) i
    rw [Fin.cons_self_tail,before_succ] at e
    exact e.symm
  simp only [Fin.tail] at h
  simp only [h]

#print axioms thermal
#print axioms wire_head
end Bridge157
