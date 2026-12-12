import Flip156Trace
open Finset Tile148 Pauli149 Bridge155 Corner155 Corner156
open scoped Matrix BigOperators
noncomputable section
namespace Flip156
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I

theorem entries {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (c : U) (n : ℕ) (x y : Line U n) : 0 < dressed t F c n x y := by
  have edgepos (a b : Bool) : 0<edge t a b := by
    cases a <;> cases b <;> simp [edge,spin] <;> linarith
  have p (a b : U) : 0<V t a b :=
    prod_pos (fun i _ => edgepos (a i) (b i))
  have q (a : U) : 0<plane t F a := by
    apply prod_pos
    intro e _
    have w := edgepos (a e.1) (a e.2)
    unfold edge at w
    rw [pair,←mul_assoc]
    linarith
  refine mul_pos ?_ ?_
  · exact prod_pos (fun i _ => mul_pos (q _) (p _ _))
  · exact sum_pos (fun _ _ => prod_pos (fun _ _ => prod_pos
      (fun _ _ => mul_pos (mul_pos (q _) (p _ _)) (p _ _)))) univ_nonempty

theorem trace_pos {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (c : U) (n k : ℕ) : 0 < Matrix.trace ((dressed t F c n)^(k+1)) := by
  have a (j : ℕ) (x y : Line U n) : 0<((dressed t F c n)^(j+1)) x y := by
    induction j generalizing y with
    | zero =>
      rw [pow_one]
      exact entries ht lt _ _ _ _ _
    | succ j ih =>
      rw [pow_succ _ (j+1),Matrix.mul_apply]
      exact sum_pos (fun _ _ => mul_pos (ih _) (entries ht lt F c n _ _)) univ_nonempty
  exact sum_pos (fun i _ => a k i i) univ_nonempty

theorem ratio_lt {t : ℝ} (ht : 0<t) : low t/high t < 1 := by
  rw [div_lt_one (high_pos ht.le)]
  unfold low high
  linarith [pow_pos ht 3]

theorem trace_strict {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (c : U) (e : I × I) (he : e∈F) (hc : c e.1≠c e.2) (n k : ℕ) :
    Matrix.trace ((dressed t F c (n+1))^(k+1)) <
    Matrix.trace ((dressed t F plus (n+1))^(k+1)) := by
  refine lt_of_le_of_lt (trace_edge t ht.le lt.le F c e he hc n k) ?_
  have p := div_nonneg (low_nonneg ht.le lt.le) (high_pos ht.le).le
  have q := pow_lt_pow_left (ratio_lt ht) p (Nat.succ_ne_zero k)
  rw [one_pow] at q
  exact mul_lt_of_lt_one_left (trace_pos ht lt F plus _ _) q

#print axioms trace_pos
#print axioms trace_strict
end Flip156
