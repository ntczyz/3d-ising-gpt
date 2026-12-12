import Fold154Force
open Finset
open scoped BigOperators
noncomputable section
namespace Fold154

/-- A deterministic adaptive exploration. Query the children after a closed or open edge. -/
inductive Tree
| done
| query (closed opened : Tree)

def depth : Tree → ℕ
  | .done => 0
  | .query a b => max (depth a) (depth b)+1

def harmonic : ℕ → ℝ
  | 0 => 0
  | n+1 => harmonic n + 1/((n:ℝ)+1)

theorem harm_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic]
  exact le_add_of_nonneg_right (by positivity)

theorem harm_log (n : ℕ) : harmonic (n+1) ≤ 1+Real.log ((n:ℝ)+1) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [show harmonic (n+1+1)=harmonic (n+1)+1/((↑(n+1 : ℕ):ℝ)+1) from rfl]
    push_cast
    have p : 0<(n:ℝ)+1 := by positivity
    have q : 0<(n:ℝ)+1+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos p q)
    rw [Real.log_div p.ne' q.ne'] at h
    have e : ((n:ℝ)+1)/((n:ℝ)+1+1)+1/((n:ℝ)+1+1)=1 := by
      rw [←add_div,div_self q.ne']
    linarith only [ih,h,e]

/-- Expected squared centered score divided by the number of revealed edges. -/
def risk (p : ℝ) : Tree → ℕ → ℝ → ℝ
  | .done,k,y => y^2/(k:ℝ)
  | .query a b,k,y =>
      (1-p)*risk p a (k+1) (y+p)+p*risk p b (k+1) (y+(p-1))

theorem denom (k : ℕ) (y : ℝ) (ok : k=0 → y=0) :
    y^2/((k:ℝ)+1) ≤ y^2/(k:ℝ) := by
  by_cases e : k=0
  · simp [ok e]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero e)
    (le_add_of_nonneg_right one_pos.le)

theorem risk_bound {p : ℝ} (lo : 0≤p) (hi : p≤1) (T : Tree) (n k : ℕ) (t : depth T≤n)
    (y : ℝ) (ok : k=0 → y=0) :
    risk p T k y ≤ y^2/(k:ℝ)+p*(1-p)*(harmonic (k+n)-harmonic k) := by
  induction T generalizing n k y with
  | done =>
    rw [risk]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi))
      (sub_nonneg.mpr (harm_mono (Nat.le_add_right k n))))
  | query a b ia ib =>
    simp only [depth] at t
    cases n with
    | zero => omega
    | succ n =>
      have l := ia n (k+1) (by omega) (y+p) (by omega)
      have r := ib n (k+1) (by omega) (y+(p-1)) (by omega)
      rw [risk]
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hi))
        (mul_le_mul_of_nonneg_left r lo)) ?_
      rw [show k+1+n=k+n.succ by omega,show harmonic (k+1)=harmonic k+1/((k:ℝ)+1) from rfl]
      push_cast
      have z := denom k y ok
      simp only [div_eq_mul_inv,Nat.succ_eq_add_one] at z ⊢
      linarith only [z]

theorem stopped {p : ℝ} (lo : 0≤p) (hi : p≤1) (T : Tree) (n : ℕ) (h : depth T≤n) :
    risk p T 0 0 ≤ p*(1-p)*harmonic n := by
  simpa [harmonic] using risk_bound lo hi T n 0 h 0 (fun _ => rfl)

theorem contact (p : ℝ) (n : ℕ) (h : n≤2) :
    (1-p)*p*n+p*(p-1)*(if n=0 then 0 else 1)=p*(1-p)*(if n=2 then 1 else 0) := by
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with e|e|e <;> simp [e] <;> ring

theorem young (a y : ℝ) (k : ℕ) (ok : k=0 → y=0) :
    2*a*y ≤ a^2*(k:ℝ)+y^2/(k:ℝ) := by
  by_cases e : k=0
  · simp [e,ok e]
  have h : 0<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
  rw [←sub_le_iff_le_add',le_div_iff h]
  nlinarith only [sq_nonneg (a*k-y)]

#print axioms stopped
#print axioms contact
#print axioms young
#print axioms harm_log
end Fold154
