import Flip156Triangle
open Finset Tile148 Pauli149 Bridge155 Corner155
open scoped Matrix BigOperators
noncomputable section
namespace Flip156
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I

/-- An ordered list of m vertex-disjoint edges across the change of sign of c. -/
inductive Packing (c : U) : Finset (I × I) → Finset I → ℕ → Prop
  | empty (F : Finset (I × I)) (J : Finset I) : Packing c F J 0
  | step {F : Finset (I × I)} {J : Finset I} {m : ℕ} {e : I × I}
      (he : e∈F) (hi : e.1∈J) (hj : e.2∈J) (hc : c e.1≠c e.2)
      (rest : Packing c (F.erase e) ((J.erase e.1).erase e.2) m) : Packing c F J (m+1)

theorem pack_one (F : Finset (I × I)) (c : U) (e : I × I)
    (he : e∈F) (hc : c e.1≠c e.2) : Packing c F univ 1 :=
  .step he (mem_univ _) (mem_univ _) hc (.empty _ _)

def edgeProduct (t : ℝ) (F : Finset (I × I)) (J : Finset I) (c x : U) :=
  plane t F x * ∏ i∈J,edge t (c i) (x i)

theorem peel (t : ℝ) {F : Finset (I × I)} {J : Finset I} {e : I × I}
    (he : e∈F) (hi : e.1∈J) (hj : e.2∈J) (ne : e.1≠e.2) (c x : U) :
    edgeProduct t F J c x =
      ((1+t*pair x e)*edge t (c e.1) (x e.1)*edge t (c e.2) (x e.2)) *
        edgeProduct t (F.erase e) ((J.erase e.1).erase e.2) c x := by
  have hj' : e.2∈J.erase e.1 := mem_erase.mpr ⟨Ne.symm ne,hj⟩
  unfold edgeProduct plane
  rw [←mul_prod_erase F _ he,←mul_prod_erase J _ hi,←mul_prod_erase (J.erase e.1) _ hj']
  ring

namespace Dom
variable {X : Type*} [Grid X] {n : ℕ}

theorem packed (t : ℝ) (ht : 0≤t) (lt : t≤1) {F : Finset (I × I)} {J : Finset I}
    {c : U} {m : ℕ} (h : Packing c F J m) {a : X → U} (ha : Lin a) :
    Dom (fun x => low t^m*edgeProduct t F J plus (a x))
        (fun x => high t^m*edgeProduct t F J c (a x)) := by
  induction h with
  | empty F J =>
    simp only [pow_zero,one_mul,edgeProduct]
    exact mul (graph _ ht F ha) (prod J
      (fun x i => edge t false (a x i)) (fun x i => edge t (c i) (a x i))
      (fun i _ => external t ht _ (ha.atI i)))
  | @step F J m e he hi hj hc _ ih =>
    have ne : e.1≠e.2 := fun p => hc (congrArg c p)
    have d := mul (triangle t ht lt _ _ hc (ha.atI e.1) (ha.atI e.2)) ih
    convert d using 1 <;> funext <;> rw [peel _ he hi hj ne,pow_succ] <;>
      simp only [pair,plus] <;> ring

theorem full_wire (t : ℝ) (ht : 0≤t) (lt : t≤1) {F : Finset (I × I)}
    {c : U} {m : ℕ} (h : Packing c F univ m)
    {u : X → Line U (n+1)} (hu : Lin u) :
    Dom (fun x => low t^m*wire (plane t F) (V t) plus (u x))
        (fun x => high t^m*wire (plane t F) (V t) c (u x)) := by
  have a : Lin (fun x => Fin.tail (u x)) := by
    intro x y
    funext i
    exact congrFun (hu x y) i.succ
  have d := mul (packed _ ht lt h (hu.atI 0)) (branch _ ht F (hu.atI 0) a)
  have eq (b : U) (v : Line U (n+1)) :
      wire (plane t F) (V t) b v =
        edgeProduct t F univ b (v 0) * wire (plane t F) (V t) (v 0) (Fin.tail v) :=
    Eq.trans (congrArg (wire (plane t F) (V t) b) (Fin.cons_self_tail v).symm)
      (Flip155.wire_cons _ _ _ _ _)
  simpa only [eq,←mul_assoc] using d

theorem dressed (t : ℝ) (ht : 0≤t) (lt : t≤1) {F : Finset (I × I)}
    {c : U} {m : ℕ} (h : Packing c F univ m)
    {u v : X → Line U (n+1)} (hu : Lin u) (hv : Lin v) :
    Dom (fun x => low t^m*Corner156.dressed t F plus (n+1) (u x) (v x))
        (fun x => high t^m*Corner156.dressed t F c (n+1) (u x) (v x)) := by
  simpa only [Corner156.dressed,mul_assoc] using
    mul (full_wire t ht lt h hu) (corner t ht F hu hv)
end Dom
#print axioms Dom.packed
#print axioms Dom.dressed
end Flip156
