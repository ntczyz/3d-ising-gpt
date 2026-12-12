import Flip155Wire
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155
open scoped BigOperators Matrix
noncomputable section
namespace Flip155
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "U" => Config I

def Paired (C : Sq (Line U n)) (b : U) (r : ℝ) :=
  C*Matrix.diagonal sign*twist b C=r • Matrix.diagonal sign

theorem entry {C : Sq (Line U n)} {b : U} {r : ℝ} (p : Paired C b r) (x z : Line U n) :
    (∑ y,C x y*sign y*C (alt b y) (alt b z)) =
      r*(if x=z then sign x else 0) := by
  have e := congrArg (fun M : Sq (Line U n) => M x z) p
  dsimp only at e
  rw [Matrix.mul_apply] at e
  simpa only [Matrix.mul_diagonal,twist,Matrix.smul_apply,Matrix.diagonal_apply,smul_eq_mul] using e

theorem core_entry (t : ℝ) (F : Finset (I×I)) (C : Sq (Line U n)) (a d : U) (x y : Line U n) :
    core (plane t F) (V t) C (Fin.cons a x) (Fin.cons d y)=
      if a=d then plane t F a * wire (plane t F) (V t) a x *
        wire (plane t F) (V t) d y * C x y else 0 := by
  simp [core]

theorem inject_flip (b a d : U) : Tile148.flip b a=Tile148.flip b d ↔ a=d :=
  (show Function.Involutive (Tile148.flip b) from flip_twice b).injective.eq_iff

theorem inject_cons (a d : U) (x z : Line U n) :
    (Fin.cons a x : Line U (n+1))=Fin.cons d z ↔ a=d ∧ x=z := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0,by simpa using congrArg Fin.tail h⟩
  rintro ⟨rfl,rfl⟩
  rfl

set_option maxHeartbeats 800000 in
theorem paired_core (t : ℝ) (F : Finset (I×I)) (b : U) (hb : ∀ e∈F,b e.1≠b e.2)
    {C : Sq (Line U n)} {r : ℝ} (p : Paired C (opp b) r) :
    Paired (core (plane t F) (V t) C) b (dPair t F*wirePair t F n^2*r) := by
  unfold Paired
  ext u v
  rw [←Fin.cons_self_tail u,←Fin.cons_self_tail v,Matrix.mul_apply,line_sum]
  let a := u 0
  let d := v 0
  let x := Fin.tail u
  let z := Fin.tail v
  let L : Sq (Line U (n+1)) := core (plane t F) (V t) C
  change (∑ k,∑ y : Line U n,(L * Matrix.diagonal (sign (I:=I) (n:=n+1))) (Fin.cons a x) (Fin.cons k y)*
      twist b L (Fin.cons k y) (Fin.cons d z))=_
  rw [sum_eq_single a]
  · simp only [L,Matrix.mul_diagonal,core_entry,sign_cons,twist,alt_cons,inject_flip,if_true,
      Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,inject_cons]
    by_cases h : a=d
    · have q := plane_pair t F b hb a
      have e := entry p x z
      let W := wire (n:=n) (plane t F) (V t)
      have m (y : Line U n) :
          plane t F a * W a x * W a y * C x y * (parity a * sign y) *
          (plane t F (Tile148.flip b a) * W (Tile148.flip b a) (alt (opp b) y) *
            W (Tile148.flip b a) (alt (opp b) z) * C (alt (opp b) y) (alt (opp b) z)) =
          (dPair t F * wirePair t F n * parity a * W a x * W (Tile148.flip b a) (alt (opp b) z)) *
            (C x y * sign y * C (alt (opp b) y) (alt (opp b) z)) := by
        have r1 : W a y*W (Tile148.flip b a) (alt (opp b) y)=wirePair t F n :=
          wire_pair t F b hb a y
        have r2 : plane t F a*plane t F (Tile148.flip b a)=dPair t F := q
        rw [←r1,←r2]
        ring
      simp only [←h,if_true]
      change (∑ y : Line U n,plane t F a * W a x * W a y * C x y * (parity a * sign y) *
        (plane t F (Tile148.flip b a) * W (Tile148.flip b a) (alt (opp b) y) *
          W (Tile148.flip b a) (alt (opp b) z) * C (alt (opp b) y) (alt (opp b) z))) =
          dPair t F * wirePair t F n ^ 2 * r * (if a=d ∧ x=z then parity a*sign x else 0)
      simp only [m,←mul_sum,e,←h,true_and]
      by_cases g : x=z
      · rw [←g,if_pos rfl,if_pos rfl]
        have r1 : W a x*W (Tile148.flip b a) (alt (opp b) x)=wirePair t F n :=
          wire_pair t F b hb a x
        rw [←r1]
        ring
      simp [g]
    · simp only [show u 0≠v 0 from h,h,if_false,false_and,mul_zero,sum_const_zero]
  · intro k _ hk
    simp only [L,Matrix.mul_diagonal,core_entry,if_neg (Ne.symm hk),zero_mul,sum_const_zero]
  intro e
  exact (e (mem_univ _)).elim

#print axioms paired_core
end Flip155
