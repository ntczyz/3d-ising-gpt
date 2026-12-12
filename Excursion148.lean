import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel

namespace Excursion148
open scoped BigOperators Matrix

-- An exceptional seam. A source on each side is centred in the uncoupled law.
-- z is the first denominator coefficient. p,q are the first marginal terms.
theorem quotient (z p q c d : ℝ) :
    z*c + (d-z*c-p*q) + p*q = d := by ring

-- Contribution of two coinciding pairs to the third cumulant.
theorem duplicate_pair (m a g : ℝ) :
    a - m*g - m*g - a + 2*m*m*a = -2*m*(g-m*a) := by ring

section Matrices
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem seam_cancel (K L F T Z : Matrix ι ι ℝ) (H J : Matrix ι κ ℝ)
    (hF : J*Jᵀ = F+Z) (hK : Kᵀ = K)
    (hL : L = H*Jᵀ + K*(F+T)) (hS : L = J*Hᵀ + (F+T)*K) :
    (H+K*J)*(H+K*J)ᵀ - K*Z*K =
      L*K + K*L + H*Hᵀ - K*(F+T+T)*K := by
  rw [Matrix.transpose_add, Matrix.transpose_mul, hK]
  conv_rhs =>
    lhs
    lhs
    lhs
    rw [hL]
  conv_rhs =>
    lhs
    lhs
    rhs
    rw [hS]
  have hh : J*(Jᵀ*K) = F*K+Z*K := by
    rw [←Matrix.mul_assoc, hF, Matrix.add_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hh]
  abel

end Matrices

section Spans
variable {A : Type*} [Ring A]

def insertions (K X : A) : ℕ → A
  | 0 => X
  | n+1 => K * insertions K X n + X * K^(n+1)

theorem shift (K L R : A) (n : ℕ) :
    L*K^(n+1) + K^(n+1)*L + insertions K (L*K+K*L+R) n =
    insertions K L (n+1) + insertions K L (n+1) + insertions K R n := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, pow_one, insertions]
    abel
  | succ n ih =>
    have h := congrArg (fun X => K*X) ih
    simp only [mul_add, ←mul_assoc, ←pow_succ'] at h
    have hr (X : A) (m : ℕ) :
        insertions K X (m+1) = K * insertions K X m + X * K^(m+1) := by rw [insertions]
    rw [hr _ n, hr L (n+1), hr R n]
    simp only [add_mul, mul_assoc, ←pow_succ'] at h ⊢
    rw [show K^(n+1+1)*L=K*(K^(n+1)*L) by rw [←mul_assoc, ←pow_succ']] at h ⊢
    calc
      _ = K*(L*K^(n+1)) + K*(K^(n+1)*L) + K*insertions K (L*K+K*L+R) n +
              L*K^(n+1+1) + L*K^(n+1+1) + R*K^(n+1) := by abel
      _ = _ := by rw [h]; abel

end Spans

section Stars
abbrev Site := ℤ × ℤ

def dirs : Finset Site := {(1,0), (-1,0), (0,1), (0,-1)}
def freeLeaves (r : Site) := dirs.filter (fun z => z-r ∉ dirs)

-- Opposite horizontal/vertical steps avoid the second tip independently.
theorem two_free (r : Site) (h : r ≠ 0) : 2 ≤ (freeLeaves r).card := by
  rcases r with ⟨x,y⟩
  let a : Site := (if x>0 then -1 else 1, 0)
  let b : Site := (0, if y>0 then -1 else 1)
  have ha : a ∈ freeLeaves (x,y) := by
    change (x,y) ≠ (0,0) at h
    simp only [freeLeaves, Finset.mem_filter, dirs, a, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Prod.mk_sub_mk, ne_eq] at *
    split <;> norm_num <;> omega
  have hb : b ∈ freeLeaves (x,y) := by
    change (x,y) ≠ (0,0) at h
    simp only [freeLeaves, Finset.mem_filter, dirs, b, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Prod.mk_sub_mk, ne_eq] at *
    split <;> norm_num <;> omega
  have hab : a ≠ b := by
    simp only [a,b,Prod.mk.injEq,ne_eq]; split_ifs <;> norm_num
  have sub : ({a,b} : Finset Site) ⊆ freeLeaves (x,y) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ha
    · exact hb
  have le := Finset.card_le_card sub
  simpa [hab] using le

noncomputable def tripleSum (X : Site → ℝ) : ℝ :=
    ∑ d ∈ dirs, (-2 * ∑ r ∈ dirs.erase d, X r)^2

theorem star_energy (X : Site → ℝ) :
    tripleSum X = 4 * (∑ r ∈ dirs, X r ^ 2) + 8 * (∑ r ∈ dirs, X r)^2 := by
  have he : ∀ d ∈ dirs, (∑ r ∈ dirs.erase d, X r) = (∑ r ∈ dirs, X r) - X d :=
    fun _ hd => Finset.sum_erase_eq_sub hd
  unfold tripleSum
  rw [Finset.sum_congr rfl (fun d hd => congrArg (fun y : ℝ => (-2*y)^2) (he d hd))]
  simp [dirs]
  ring

-- Count leaves for a non-neighbour r that are both nonadjacent to r.
noncomputable def separateCount (r : Site) : ℝ :=
  let k : ℝ := (freeLeaves r).card
  k*(k-1)/2

theorem separate_pos (r : Site) (hr : r ≠ 0) : 1 ≤ separateCount r := by
  have h : (2:ℝ) ≤ (freeLeaves r).card := by exact_mod_cast two_free r hr
  simp only [separateCount]
  nlinarith

noncomputable def selected (D : Finset Site) (X : Site → ℝ) : ℝ :=
  tripleSum X + ∑ r ∈ D, separateCount r * (-2*X r)^2

theorem center_bound (D : Finset Site) (X : Site → ℝ)
    (nz : ∀ r ∈ D, r ≠ 0) :
    4*((∑ r ∈ dirs, X r ^ 2) + ∑ r ∈ D, X r ^ 2) ≤ selected D X := by
  unfold selected
  rw [mul_add, star_energy]
  apply add_le_add
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have h := mul_le_mul_of_nonneg_right (separate_pos r (nz r hr)) (sq_nonneg (-2*X r))
    nlinarith only [h]

end Stars

#print axioms seam_cancel
#print axioms shift
#print axioms two_free
#print axioms star_energy
#print axioms center_bound
end Excursion148
