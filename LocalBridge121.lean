import Double105
import Mathlib.Tactic.Ring
namespace LocalBridge121
open Finset BigOperators
open Incident102 (sign)
open Double105

-- Conditional on the overlap mask there are two copies of this difference factor.
theorem mask_on_shared (s m t s' m' t' : ℝ) (hs : s'=s) (hm : m'= -m)
    (ht : t'=t) (sq : m^2=1) :
    (s*m-s'*m')*(m*t-m'*t')=4*s*t := by
  rw [hs,hm,ht]
  linear_combination (4*s*t)*sq

-- Free path with both ends observed. leaf elimination works at any length.
noncomputable def chains (u : ℝ) : ℕ → Bool → ℝ
  | 0 => fun s => sign s
  | n+1 => fun s => ∑ t : Bool, ((1+u*sign s*sign t)/2)*chains u n t

theorem endpoint (u : ℝ) (n : ℕ) (s : Bool) : chains u n s = u^n*sign s := by
  induction n generalizing s with
  | zero => simp [chains]
  | succ n ih =>
    simp only [chains,Fintype.sum_bool,ih]
    cases s <;> simp [sign] <;> ring

theorem keep_masks {ι : Type*} [Fintype ι] (weights gain : ι → ℝ) (s : Finset ι)
    (b prob : ℝ) (hw : ∀ i,0≤weights i) (hg : ∀ i,0≤gain i)
    (hb : 0≤b) (hsel : ∀ i∈s,b≤gain i) (hmass : prob≤∑ i∈s,weights i) :
    prob*b ≤ ∑ i,weights i*gain i := by
  calc
    _ ≤ (∑ i∈s,weights i)*b := mul_le_mul_of_nonneg_right hmass hb
    _ = ∑ i∈s,weights i*b := Finset.sum_mul _ _ _
    _ ≤ ∑ i∈s,weights i*gain i := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hsel i hi) (hw i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => mul_nonneg (hw i) (hg i))

theorem telescope_line (f : ℕ → ℝ) (n : ℕ) :
    (∑ i∈range n,(f (i+1)-f i))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem telescope_square (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ i∈range n, ∑ j∈range n,
      ((f (i+1) (j+1)-f i (j+1))-(f (i+1) j-f i j)))=
       f n n-f 0 n-(f n 0-f 0 0) := by
  have h (i : ℕ) := telescope_line (fun j => f (i+1) j - f i j) n
  simp only [h]
  rw [Finset.sum_sub_distrib,telescope_line (fun i => f i n),telescope_line (fun i => f i 0)]

end LocalBridge121


