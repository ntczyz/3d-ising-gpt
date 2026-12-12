import Rebuild153
open Finset Real
open scoped BigOperators
noncomputable section
namespace Disjoint153
variable {U : Type*} [Fintype U] [DecidableEq U]
variable {A : (U → U → ℝ) → ℝ}
variable {P Q : U → U → ℝ} {π : U → ℝ} {d r : ℝ}

def Close (A : (U → U → ℝ) → ℝ) (P : U → U → ℝ) (π : U → ℝ) (d : ℝ) :=
  ∀ f, (∀ i j, |f i j|≤1) → |A f-avg π (row P f)| ≤ d
def deviation (Q P : U → U → ℝ) (i : U) := ∑ j, |Q i j-P i j|

theorem left_close (a : FlowLaw A) (p : Mixing P π r) (c : Close A P π d)
    (g : U → ℝ) (hg : ∀ i, |g i|≤1) :
    |avg (marginal A) g-avg π g| ≤ d := by
  have b := c (fun i _ => g i) (fun i _ => hg i)
  rw [a.marginal_value g] at b
  have e : row P (fun i _ => g i)=g := by
    funext i
    simp only [row,←sum_mul,p.row_sum,one_mul]
  rwa [e] at b

theorem row_close (a : FlowLaw A) (p : Mixing P π r) (c : Close A P π d) :
    avg π (deviation (rebuild A) P) ≤ 2*d := by
  let Q := rebuild A
  let f := fun i j => if P i j ≤ Q i j then (1:ℝ) else -1
  have h (i j) : |f i j| ≤ 1 := by dsimp only [f]; split <;> norm_num
  have b := c f h
  rw [a.represent f] at b
  have k : ∀ i, |row Q f i| ≤ 1 := fun i =>
    (avg_abs (p:=Q i) (a.stoch.1 i) (h i)).trans_eq (a.stoch.2 i)
  have u := left_close a p c _ k
  have e : avg π (deviation Q P) = avg π (row Q f)-avg π (row P f) := by
    simp only [avg,row,deviation,←sum_sub_distrib,←mul_sub]
    apply sum_congr rfl
    intro i _
    congr 1
    apply sum_congr rfl
    intro j _
    dsimp only [f]
    split
    next hj => rw [abs_of_nonneg (sub_nonneg.mpr hj)]; ring
    next hj => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hj))]; ring
  change avg π (deviation Q P) ≤ _
  rw [e]
  change |avg (marginal A) (row Q f) - _| ≤ _ at b
  linarith [(abs_le.mp u).1,(abs_le.mp b).2]

def propagate (P : U → U → ℝ) (g : U → ℝ) (i : U) := ∑ j,P i j*g j

def envelope (Q P : U → U → ℝ) : ℕ → U → ℝ
  | 0, _ => 0
  | n+1, i => deviation Q P i + propagate P (envelope Q P n) i

theorem invariant_action (p : Mixing P π r) (g : U → ℝ) :
    avg π (propagate P g)=avg π g := by
  simp only [avg,propagate,mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,p.invariant]

theorem envelope_cost (a : FlowLaw A) (p : Mixing P π r) (c : Close A P π d) (n : ℕ) :
    avg π (envelope (rebuild A) P n) ≤ n*(2*d) := by
  induction n with
  | zero => simp [avg,envelope]
  | succ n ih =>
    have e : avg π (envelope (rebuild A) P (n+1)) =
        avg π (deviation (rebuild A) P) + avg π (propagate P (envelope (rebuild A) P n)) := by
      simp only [avg,envelope,mul_add,sum_add_distrib]
    rw [e,invariant_action p,Nat.cast_succ]
    linarith [row_close a p c]

#print axioms row_close
#print axioms envelope_cost
end Disjoint153
