import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SeamDecode113

-- Negative columns in the first k columns of a two-row strip.
def pref (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => pref s k + (if s k then 1 else 0)

theorem prefix_le (s : Nat → Bool) (k : Nat) : pref s k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih => simp only [pref]; split <;> omega

-- Distances in site bits to the left and right end caps and their complements.
def key (w n k p : Nat) :=
  let l := 2*(n+k-2*p)
  let r := 2*(n+k)
  min (min l r) (min (2*w-l) (2*w-r))

theorem read_cap {w m n k p : Nat} (hw : 4*m < w)
    (hn : n ≤ m) (hk : k ≤ m) (hp : p ≤ n) (hq : p ≤ k) :
    key w n k p + 4*p = 2*(n+k) := by
  simp only [key, Nat.min_def]
  split <;> split <;> split <;> omega

theorem recover_prefix {a b : Nat → Bool} {m : Nat}
    (h : ∀ k, k ≤ m → pref a k = pref b k) :
    ∀ i, i < m → a i = b i := by
  intro i hi
  have h₀ := h i (by omega)
  have h₁ := h (i+1) (by omega)
  simp only [pref] at h₁
  cases ha : a i <;> cases hb : b i <;> first | rfl | (simp [ha,hb] at h₁; omega)

def bit (b : Bool) : Nat := if b then 1 else 0
def volume (cols : List (Bool × Bool)) : Nat :=
  (cols.map (fun c => bit c.1 + bit c.2)).sum
def rungs (cols : List (Bool × Bool)) : Nat :=
  (cols.map (fun c => bit (xor c.1 c.2))).sum
def doubles (cols : List (Bool × Bool)) : Nat :=
  (cols.map (fun c => bit (c.1 && c.2))).sum

theorem parityIdentity (cols : List (Bool × Bool)) :
    volume cols = rungs cols + 2*doubles cols := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨a,b⟩ := c
    cases a <;> cases b <;>
      simp [volume,rungs,doubles,bit] at * <;> omega

theorem energy_two_even {cols : List (Bool × Bool)} {k jumps : Nat}
    (hv : volume cols = 2*k) (he : jumps + rungs cols = 2) :
    (rungs cols = 0 ∧ jumps = 2) ∨ (jumps = 0 ∧ rungs cols = 2) := by
  have := parityIdentity cols
  omega

-- The target-class Boltzmann factor and the other cap are common.
private theorem expPair_inj {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x + 1/x = y + 1/y) : x = y := by
  have hx0 : x ≠ 0 := by linarith
  have hy0 : y ≠ 0 := by linarith
  field_simp [hx0,hy0] at h
  have f : (x-y)*(x*y-1)=0 := by nlinarith
  rcases mul_eq_zero.mp f with e | e
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem weight_injective {K A d e right common : ℝ} (hK : 0 < K)
    (hc : 0 < common) (hd : 2*d ≤ A) (he : 2*e ≤ A)
    (h : let f := fun t => Real.exp (K*(A-2*t)) + 1/Real.exp (K*(A-2*t))
         common*(f d+right) = common*(f e+right)) : d = e := by
  have eq := add_right_cancel (mul_left_cancel₀ (ne_of_gt hc) h)
  have p := expPair_inj (Real.one_le_exp (by exact mul_nonneg hK.le (sub_nonneg.mpr hd)))
    (Real.one_le_exp (by exact mul_nonneg hK.le (sub_nonneg.mpr he))) eq
  have r := mul_left_cancel₀ (ne_of_gt hK) (Real.exp_injective p)
  linarith only [r]
#print axioms weight_injective
#print axioms energy_two_even
#print axioms read_cap
#print axioms recover_prefix
end SeamDecode113





