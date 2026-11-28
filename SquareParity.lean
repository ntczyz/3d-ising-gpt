import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SquareParity
open scoped BigOperators

-- Boundary syndrome on an oriented four-cycle. At each vertex xor the
-- incoming and outgoing occupation bits. Mask coordinates run cyclically.
def boundary (m : Nat) := m ^^^ ((2*m)%16 + m/8)
def count (m : Nat) := m%2 + (m/2)%2 + (m/4)%2 + (m/8)%2

theorem complement_table : ∀ m : Fin 8,
    boundary m.val = boundary (15-m.val) ∧ count m.val + count (15-m.val) = 4 := by decide

theorem eight_distinct : ∀ i j : Fin 8,
    boundary i.val = boundary j.val → i = j := by decide

-- Recombine the sixteen edge patterns into eight different vertex
-- syndromes. The generic continuation can already include all other faces.
theorem local_fold (t : ℝ) (f : Nat → ℝ) :
    (∑ i : Fin 16, t^(count i.val) * f (boundary i.val)) =
    ∑ i : Fin 8, (t^(count i.val) + t^(count (15-i.val))) * f (boundary i.val) := by
  simp [Fin.sum_univ_succ, count, boundary]
  simp only [(show (1 ^^^ 2 : Nat) = 3 by decide),
    (show (2 ^^^ 4 : Nat) = 6 by decide),
    (show (3 ^^^ 6 : Nat) = 5 by decide),
    (show (4 ^^^ 8 : Nat) = 12 by decide),
    (show (5 ^^^ 10 : Nat) = 15 by decide),
    (show (6 ^^^ 12 : Nat) = 10 by decide),
    (show (7 ^^^ 14 : Nat) = 9 by decide),
    (show (8 ^^^ 1 : Nat) = 9 by decide),
    (show (9 ^^^ 3 : Nat) = 10 by decide),
    (show (10 ^^^ 5 : Nat) = 15 by decide),
    (show (11 ^^^ 7 : Nat) = 12 by decide),
    (show (12 ^^^ 9 : Nat) = 5 by decide),
    (show (13 ^^^ 11 : Nat) = 6 by decide),
    (show (14 ^^^ 13 : Nat) = 3 by decide),
    (show (15 ^^^ 15 : Nat) = 0 by decide)]
  ring

-- Each face maps its four local boundary bits into global vertex bits.
-- The identifications, free boundary or torus, are encoded by these maps.
-- One can free a vertex bit once its last incident face has been seen.
def full (t : ℝ) (finish : Nat → ℝ) : List (Nat → Nat) → Nat → ℝ
  | [], q => finish q
  | put :: fs, q => ∑ i : Fin 16, t^(count i.val) *
      full t finish fs (q ^^^ put (boundary i.val))

def folded (t : ℝ) (finish : Nat → ℝ) : List (Nat → Nat) → Nat → ℝ
  | [], q => finish q
  | put :: fs, q => ∑ i : Fin 8, (t^(count i.val) + t^(count (15-i.val))) *
      folded t finish fs (q ^^^ put (boundary i.val))

theorem exact_recurrence (t : ℝ) (finish : Nat → ℝ)
    (fs : List (Nat → Nat)) (q : Nat) : full t finish fs q = folded t finish fs q := by
  induction fs generalizing q with
  | nil => rfl
  | cons put fs ih =>
    simp only [full, folded, ih]
    exact local_fold t (fun s => folded t finish fs (q ^^^ put s))

-- Relative coset weight for a principal plaquette with k of its edges
-- occupied by an auxiliary representative.
noncomputable def ratio (t : ℝ) := (t+t^3)/(1+t^4)
noncomputable def weight (t : ℝ) (k : Nat) := (t^k + t^(4-k))/(1+t^4)

theorem ratio_range (t : ℝ) (lo : 0≤t) (hi : t≤1) : 0 ≤ ratio t ∧ ratio t ≤ 1 := by
  have d : 0 < 1+t^4 := by positivity
  constructor
  · exact div_nonneg (add_nonneg lo (pow_nonneg lo 3)) d.le
  · unfold ratio
    apply (div_le_iff d).mpr
    have cube : t^3 ≤ (1:ℝ)^3 := pow_le_pow_left lo hi 3
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1-t^3 by linarith)]

theorem local_weight_lower (t : ℝ) (lo : 0≤t) (hi : t≤1)
    (k : ℕ) (hk : k ≤ 4) : (ratio t)^k ≤ weight t k := by
  obtain ⟨r0,r1⟩ := ratio_range t lo hi
  have d : 0 < 1+t^4 := by positivity
  have unit : 1+t^4 ≠ 0 := d.ne'
  interval_cases k
  · simp [weight, unit]
  · simp [weight, ratio]
  · have id : weight t 2 - (ratio t)^2 = t^2*(1-t^2)^2/(1+t^4)^2 := by
      unfold weight ratio
      change (t^2 + t^2)/(1+t^4) - ((t+t^3)/(1+t^4))^2 = _
      field_simp [unit]; ring
    exact sub_nonneg.mp (id ▸ div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  · have h := pow_le_pow_of_le_one r0 r1 (show 1 ≤ 3 by decide)
    simpa [ratio,weight,add_comm] using h
  · have h := pow_le_pow_of_le_one r0 r1 (show 0 ≤ 4 by decide)
    simpa [weight,show t^4+1 ≠ 0 by linarith,add_comm] using h

-- A basis class is selected zero or one times. If a selected class uses
-- at most four edges, symmetric difference only decreases the resulting
-- total occupation relative to four times the number of selected classes.
def occupationSum (r : ℝ) : ℕ → ℕ → ℝ
  | 0, j => r^(4*j)
  | n+1, j => occupationSum r n j + occupationSum r n (j+1)

theorem basis_sum (r : ℝ) (n j : ℕ) :
    occupationSum r n j = r^(4*j)*(1+r^4)^n := by
  induction n generalizing j with
  | zero => simp [occupationSum]
  | succ n ih =>
    simp only [occupationSum, ih, Nat.mul_add, Nat.mul_one, pow_add, pow_succ (1+r^4)]
    ring

-- Multiply the paired weights before summing over independent classes.
-- A parity representative can cancel shared edges and has total size ≤4*j.
theorem representative_lower {I : Type*} [Fintype I] (t : ℝ)
    (lo : 0≤t) (hi : t≤1) (k : I → ℕ) (j : ℕ)
    (four : ∀ i, k i ≤ 4) (support : (∑ i, k i) ≤ 4*j) :
    (ratio t)^(4*j) ≤ ∏ i, weight t (k i) := by
  obtain ⟨r0,r1⟩ := ratio_range t lo hi
  calc (ratio t)^(4*j) ≤ (ratio t)^(∑ i, k i) := pow_le_pow_of_le_one r0 r1 support
       _ = ∏ i, ratio t^(k i) := Finset.prod_pow_eq_pow_sum .. |>.symm
       _ ≤ _ := Finset.prod_le_prod (fun i _ => pow_nonneg r0 _)
         (fun i _ => local_weight_lower t lo hi _ (four i))

#print axioms representative_lower
#print axioms exact_recurrence
#print axioms local_weight_lower
#print axioms basis_sum
end SquareParity



