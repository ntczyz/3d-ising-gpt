import Flip156
open Finset Tile148 Pauli149 Bridge155 Corner155
open scoped Matrix BigOperators
noncomputable section
namespace Flip156
open Grid
variable {X Y Z : Type*} [Grid X] [Grid Y] [Grid Z] {n : ℕ}
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I

theorem Lin.atI {J : Type*} {f : X → J → Y} (h : Lin f) (i : J) :
    Lin (fun x => f x i) := by
  intro x y
  exact congrFun (h x y) i

theorem Lin.left {f : X → Y} (h : Lin f) : Lin (fun x : X × Z => f x.1) :=
  fun x y => h x.1 y.1

theorem Lin.right : Lin (fun x : X × Y => x.2) := fun _ _ => rfl

theorem Lin.prior {f : X → Y} {g : X → Line Y n}
    (h : Lin f) (k : Lin g) (i : Fin n) : Lin (fun x => before (f x) (g x) i) := by
  by_cases b : i.val=0
  · simpa only [before,dif_pos b] using h
  simpa only [before,dif_neg b] using k.atI (⟨i.val-1,by omega⟩ : Fin n)

theorem Lin.toSpin {a : X → Bool} (h : Lin a) : Char (fun x => spin (a x)) := by
  intro x y
  dsimp only
  rw [h]
  cases a x <;> cases a y <;> norm_num [spin,mix]

namespace Dom

theorem edge_same (t : ℝ) (ht : 0≤t) {a b : X → Bool} (ha : Lin a) (hb : Lin b) :
    Dom (fun x => edge t (a x) (b x)) (fun x => edge t (a x) (b x)) := by
  have d := mul (const (X:=X) (show |(1:ℝ)/2|≤1/2 by rw [abs_of_nonneg (by norm_num)]))
    (add one (atom (ha.toSpin.prod hb.toSpin) (le_of_eq (abs_of_nonneg ht))))
  convert d using 1 <;> funext <;> unfold edge <;> ring

theorem vertical (t : ℝ) (ht : 0≤t) {a b : X → U} (ha : Lin a) (hb : Lin b) :
    Dom (fun x => V t (a x) (b x)) (fun x => V t (a x) (b x)) :=
  prod univ (fun x i => edge t (a x i) (b x i)) (fun x i => edge t (a x i) (b x i))
    (fun i _ => edge_same _ ht (ha.atI i) (hb.atI i))

theorem graph (t : ℝ) (ht : 0≤t) (F : Finset (I × I)) {a : X → U} (ha : Lin a) :
    Dom (fun x => plane t F (a x)) (fun x => plane t F (a x)) := by
  refine prod F (fun x e => 1+t*pair (a x) e) (fun x e => 1+t*pair (a x) e) ?_
  intro e _
  exact add one (atom ((ha.atI e.1).toSpin.prod (ha.atI e.2).toSpin)
    (le_of_eq (abs_of_nonneg ht)))

theorem branch (t : ℝ) (ht : 0≤t) (F : Finset (I × I)) {a : X → U}
    {u : X → Line U n} (ha : Lin a) (hu : Lin u) :
    Dom (fun x => wire (plane t F) (V t) (a x) (u x))
        (fun x => wire (plane t F) (V t) (a x) (u x)) := by
  let p := fun x i => plane t F (u x i)*V t (before (a x) (u x) i) (u x i)
  refine prod univ p p ?_
  intro i _
  exact mul (graph t ht F (hu.atI i)) (vertical t ht (ha.prior hu i) (hu.atI i))

theorem corner (t : ℝ) (ht : 0≤t) (F : Finset (I × I)) {u v : X → Line U n}
    (hu : Lin u) (hv : Lin v) :
    Dom (fun x => square (plane t F) (V t) n (u x) (v x))
        (fun x => square (plane t F) (V t) n (u x) (v x)) := by
  let p := fun (x : X × Line (Line U n) n) =>
    grid (plane t F) (V t) (u x.1) (v x.1) x.2
  refine sum (p:=p) (q:=p) ?_
  have h : Lin (fun x : X × Line (Line U n) n => x.2) := Lin.right
  let r := fun (x : X × Line (Line U n) n) i j =>
    plane t F (x.2 i j)*V t (before (u x.1) x.2 i j) (x.2 i j)*
      V t (before (v x.1 i) (x.2 i) j) (x.2 i j)
  refine prod univ (fun x i => ∏ j,r x i j) (fun x i => ∏ j,r x i j) ?_
  intro i _
  refine prod univ (fun x j => r x i j) (fun x j => r x i j) ?_
  intro j _
  have a := (h.atI i).atI j
  exact mul (mul (graph _ ht F a) (vertical _ ht ((hu.left.prior h i).atI j) a))
    (vertical _ ht (((hv.left.atI i).prior (h.atI i)) j) a)

end Dom
#print axioms Dom.branch
#print axioms Dom.corner
end Flip156
