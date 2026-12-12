import Fold164Ledger
open Finset Classical Fold160 Fold161 Fold162 Fold163
open scoped BigOperators
noncomputable section
namespace Fold164
variable {n : ℕ}

theorem saved_cap (p : ArrayC (n+1)) :
    0 < saved p ∧ saved p ≤ (2:ℝ)^(2^n) := by
  have v (i : Node n) : 0 < loss p i ∧ loss p i ≤ 2 := by rw [loss]; split <;> norm_num
  constructor
  · exact prod_pos (fun i _ => (v i).1)
  · have w : (∏ _ : Node n,(2:ℝ)) = 2^(2^n) := by
      simp [Node,Fintype.card_fun]
    rw [←w]
    exact prod_le_prod (fun i _ => (v i).1.le) (fun i _ => (v i).2)

theorem cap {n : ℕ} {p : ArrayC n} {z : ℝ} (e : trace n p z) :
    0 < z ∧ 2*z ≤ (2:ℝ)^(2^n) := by
  induction n generalizing z with
  | zero =>
    rw [trace] at e
    norm_num [e]
  | succ m ih =>
    rw [trace] at e
    obtain ⟨S,_,w,t,rfl⟩ := e
    obtain ⟨l,u⟩ := ih t
    obtain ⟨a,b⟩ := saved_cap p
    refine ⟨mul_pos a l,?_⟩
    rw [mul_left_comm,pow_succ 2 m,mul_two,pow_add]
    exact mul_le_mul b u (by positivity) (by positivity)

def noField (p : ArrayC n) := ∀ v,¬rich (p (v,none))

theorem no_saving {p : ArrayC (n+1)} (f : noField p) : saved p=1 := by
  apply prod_eq_one
  intro v _
  rw [loss,if_neg (fun g => f _ g.1)]

theorem rank_bound {p : ArrayC (n+1)} (o : oriented p) (h : positive p) (a : passes p)
    (f : noField p) : 2*total p ≤ (leaves (n+1) p : ℝ) * (2:ℝ)^(2^n) := by
  obtain ⟨z,e⟩ := along h a
  rw [←telescope o h a e]
  rw [trace] at e
  obtain ⟨S,_,w,t,rfl⟩ := e
  rw [no_saving f,one_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cap t).2 (by positivity)

#print axioms cap
#print axioms rank_bound
end Fold164
