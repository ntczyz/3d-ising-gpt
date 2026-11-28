import Mathlib.Data.Nat.Choose.Basic

namespace Apex102

-- A transverse section used by both components would need four crossings.
theorem cut_disjoint (a b : ℕ) (ha : a%2=0) (hb : b%2=0)
    (budget : a+b≤2) : a=0 ∨ b=0 := by
  omega

-- Projections of connected components are intervals. Two common integer
-- coordinates would force a shared cut between them.
theorem projection_unique (lo hi l h p q : ℤ)
    (dis : ∀ k : ℤ, lo≤k → k<hi → l≤k → k<h → False)
    (hp : lo≤p ∧ p≤hi ∧ l≤p ∧ p≤h)
    (hq : lo≤q ∧ q≤hi ∧ l≤q ∧ q≤h) : p=q := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · exact dis p hp.1 (by omega) hp.2.2.1 (by omega)
  · exact dis q hq.1 (by omega) hq.2.2.1 (by omega)

def words : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1, j+1 => words i (j+1) + words (i+1) j

theorem shuffle_count (i j : ℕ) : words i j = (i+j).choose i := by
  induction i generalizing j with
  | zero => simp [words]
  | succ i ih =>
    induction j with
    | zero => simp [words]
    | succ j hj =>
      rw [words, ih, hj]
      have e : i+1+j=i+(j+1) := by omega
      rw [e]
      rw [show i+1+(j+1)=(i+(j+1))+1 by omega]
      exact (Nat.choose_succ_succ (i+(j+1)) i).symm

theorem corner_weight (m n extra : ℕ) :
    words m n * words m n * (2*(m+n)+1+extra).choose (2*(m+n)+1) =
    ((m+n).choose m)^2 * (2*(m+n)+1+extra).choose extra := by
  rw [shuffle_count, Nat.pow_succ, Nat.pow_one, @Nat.choose_symm_add (2*(m+n)+1) extra]

-- One backwards y step must occupy its own slot among b transverse/axial
-- separator steps. The ratio to the directed coefficient is b*(b+1)/(m+1).
theorem single_detour (m b : ℕ) :
    (m+b).choose (m+1) * (m+1) = (m+b).choose m * b := by
  cases b with
  | zero => simp
  | succ b =>
    have e := Nat.choose_mul (n:=m+(b+1)) (k:=m+1) (s:=m) (by omega) (by omega)
    simpa [show m+(b+1)-m=b+1 by omega, Nat.choose_succ_self_right] using e

end Apex102
