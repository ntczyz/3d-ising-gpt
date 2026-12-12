import Rows153
open Finset Real
open scoped BigOperators
noncomputable section
namespace Disjoint153
variable {U : Type*} [Fintype U] [DecidableEq U]
variable {A : (U → U → ℝ) → ℝ}
variable {P Q : U → U → ℝ} {π : U → ℝ} {d r : ℝ}

def ahead (P : U → U → ℝ) : ℕ → (List U → ℝ) → U → ℝ
  | 0, f, i => f [i]
  | n+1, f, i => ∑ j,P i j * ahead P n (fun l => f (i::l)) j

theorem ahead_norm (a : FlowLaw A) (n : ℕ) (f : List U → ℝ)
    (hf : ∀ l, |f l|≤1) (i : U) : |ahead (rebuild A) n f i| ≤ 1 := by
  induction n generalizing f i with
  | zero => exact hf _
  | succ n ih =>
    rw [ahead]
    exact (avg_abs (p:=rebuild A i) (a.stoch.1 i)
      (ih (fun l => f (i::l)) (fun _ => hf _))).trans_eq (a.stoch.2 i)

theorem ahead_gap (a : FlowLaw A) (p : Mixing P π r) (n : ℕ)
    (f : List U → ℝ) (hf : ∀ l,|f l|≤1) (i : U) :
    |ahead (rebuild A) n f i-ahead P n f i| ≤ envelope (rebuild A) P n i := by
  induction n generalizing f i with
  | zero => simp [ahead,envelope]
  | succ n ih =>
    rw [ahead,ahead,←sum_sub_distrib,envelope,deviation,propagate,←sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    let g := fun l => f (i::l)
    have hg : ∀ l,|g l|≤1 := fun _ => hf _
    have nn := (mul_nonneg p.pos.le (p.nonneg j)).trans (p.lower i j)
    let X := ahead (rebuild A) n g j
    let Y := ahead P n g j
    have eq : rebuild A i j*X - P i j*Y =
        (rebuild A i j-P i j)*X + P i j*(X-Y) := by ring
    rw [eq]
    refine (abs_add _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (ahead_norm a n g hg j)
    · rw [abs_mul,abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_left (ih g hg j) nn

def readBlock (A : (U → U → ℝ) → ℝ) (n : ℕ) (f : List U → ℝ) :=
  A (fun i j => ahead (rebuild A) n (fun l => f (i::l)) j)

theorem block_accuracy (a : FlowLaw A) (p : Mixing P π r) (c : Close A P π d)
    (n : ℕ) (f : List U → ℝ) (hf : ∀ l,|f l|≤1) :
    |readBlock A n f-avg π (ahead P (n+1) f)| ≤ (2*n+1:ℝ)*d := by
  let b := fun i j => ahead (rebuild A) n (fun l => f (i::l)) j
  have h := c b (fun i j => ahead_norm a n _ (fun _ => hf _) j)
  have k : |avg π (row P b)-avg π (ahead P (n+1) f)| ≤ avg π (envelope (rebuild A) P n) := by
    rw [←invariant_action p (envelope _ _ _)]
    unfold avg
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i _ => ?_
    rw [←mul_sub,abs_mul,abs_of_nonneg (p.nonneg i)]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
    rw [row,ahead,←sum_sub_distrib,propagate]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun j _ => ?_
    have np := (mul_nonneg p.pos.le (p.nonneg j)).trans (p.lower i j)
    rw [←mul_sub,abs_mul,abs_of_nonneg np]
    exact mul_le_mul_of_nonneg_left (ahead_gap a p n (fun l => f (i::l)) (fun _ => hf _) j) np
  exact (abs_sub_le _ _ _).trans
    ((add_le_add h (k.trans (envelope_cost a p c n))).trans_eq (by ring))

#print axioms ahead_norm
#print axioms ahead_gap
#print axioms block_accuracy
end Disjoint153
