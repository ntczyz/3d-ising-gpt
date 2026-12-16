import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring

/-! Exact two-dimensional finite-lattice extraction for infinite cylinders.
The index s is shifted by one: s = 0 is the empty diagonal. -/
namespace Geom188
open Finset
open scoped BigOperators
variable {R : Type} [CommRing R]

def line (F : ℕ → ℕ → R) (s : ℕ) : R :=
  ∑ i ∈ range s, F i (s - 1 - i)

def dx (F : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, j => F 0 j
  | i+1, j => F (i+1) j - F i j

def dy (F : ℕ → ℕ → R) : ℕ → ℕ → R
  | i, 0 => F i 0
  | i, j+1 => F i (j+1) - F i j

theorem line_dx (F : ℕ → ℕ → R) (s : ℕ) :
    line (dx F) s = line F s - line F (s-1) := by
  cases s with
  | zero => simp [line]
  | succ n =>
    unfold line
    rw [sum_range_succ', sum_range_succ' (f := fun i => F i (n+1-1-i))]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, dx]
    rw [sum_sub_distrib]
    have e : (∑ i ∈ range n, F i (n-(i+1))) =
        ∑ i ∈ range n, F i (n-1-i) := by
      refine sum_congr rfl ?_
      intro i _
      rw [show n-(i+1)=n-1-i by omega]
    rw [e]
    ring

theorem line_dy (F : ℕ → ℕ → R) (s : ℕ) :
    line (dy F) s = line F s - line F (s-1) := by
  cases s with
  | zero => simp [line]
  | succ n =>
    unfold line
    rw [sum_range_succ, sum_range_succ (f := fun i => F i (n+1-1-i))]
    simp only [Nat.add_sub_cancel, Nat.sub_self]
    rw [show dy F n 0 = F n 0 by rfl]
    have e : (∑ i ∈ range n, dy F i (n-i)) =
        ∑ i ∈ range n, (F i (n-i) - F i (n-1-i)) := by
      refine sum_congr rfl ?_
      intro i hi
      have h := mem_range.mp hi
      rw [show n-i=n-1-i+1 by omega, dy]
    rw [e,sum_sub_distrib]
    ring

def third (L : ℕ → R) (s : ℕ) : R :=
  L s - 3 * L (s-1) + 3 * L (s-2) - L (s-3)

theorem reduce_to_line (F : ℕ → ℕ → R) (s : ℕ) :
    line (dx (dx (dy F))) s = third (line F) s := by
  simp only [line_dx, line_dy, third, Nat.sub_sub]
  norm_num
  ring

/-- A support with transverse spans (1+a,b) can be translated by this
many amounts on the first axis inside a box with spans (1+i,j). -/
def ramp (a i : ℕ) : R := ↑(i+1-a)

def dif (f : ℕ → R) : ℕ → R
  | 0 => f 0
  | i+1 => f (i+1) - f i

def tensor (f g : ℕ → R) (i j : ℕ) := f i * g j

theorem dx_tensor (f g : ℕ → R) : dx (tensor f g) = tensor (dif f) g := by
  funext i j
  cases i <;> simp [dx,tensor,dif,sub_mul]

theorem dy_tensor (f g : ℕ → R) : dy (tensor f g) = tensor f (dif g) := by
  funext i j
  cases j <;> simp [dy,tensor,dif,mul_sub]

theorem dif_ramp (a i : ℕ) : dif (ramp (R := R) a) i = if a ≤ i then 1 else 0 := by
  cases i with
  | zero =>
    by_cases h : a ≤ 0
    · have : a = 0 := by omega
      simp [dif,ramp,this]
    · have : 0+1-a=0 := by omega
      rw [dif, ramp, this, Nat.cast_zero, if_neg h]
  | succ n =>
    change (ramp (R := R) a (n+1) - ramp a n) = _
    unfold ramp
    by_cases h : a ≤ n+1
    · rw [ show n+1+1-a=(n+1-a)+1 by omega,
          Nat.cast_add, Nat.cast_one, if_pos h]
      ring
    · rw [show n+1+1-a = 0 by omega,show n+1-a=0 by omega]
      simp [h]

theorem dif_twice (a i : ℕ) :
    dif (dif (ramp (R := R) a)) i = if i=a then 1 else 0 := by
  cases i with
  | zero =>
    change dif (ramp (R := R) a) 0 = _
    rw [dif_ramp]
    split_ifs <;> first | rfl | omega
  | succ n =>
    change (dif (ramp (R := R) a) (n+1) - dif (ramp a) n) = _
    rw [dif_ramp, dif_ramp]
    by_cases h : n+1=a
    · subst a; simp
    · by_cases g : a ≤ n
      · simp [g,h,show a ≤ n+1 by omega]
      · simp [g,h,show ¬ a ≤ n+1 by omega]

def translates (a b : ℕ) (c : R) : ℕ → ℕ → R :=
  tensor (ramp a) (fun j => ramp b j * c)

theorem one_shape (a b : ℕ) (c : R) (s : ℕ) :
    third (line (translates a b c)) s = if a+b<s then c else 0 := by
  rw [← reduce_to_line, translates, dy_tensor, dx_tensor, dx_tensor]
  have scale (j : ℕ) : dif (fun l => ramp b l * c) j = dif (ramp b) j * c := by
    cases j <;> simp [dif,sub_mul]
  unfold line
  simp only [tensor,dif_twice,scale,dif_ramp,ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq']
  simp only [mem_range]
  split_ifs <;> first | rfl | omega

/-- Any finite signed sum of translation multiplicities can be recovered
directly, without inversion for every individual bounding rectangle. -/
theorem box_extract {A : Type} (S : Finset A) (a b : A → ℕ) (c : A → R)
    (F : ℕ → ℕ → R) (decomp : ∀ i j, F i j = ∑ k ∈ S, translates (a k) (b k) (c k) i j)
    (r : ℕ) (cut : ∀ k ∈ S, a k + b k ≤ r) :
    third (line F) (r+1) = ∑ k ∈ S, c k := by
  have eq (n : ℕ) : line F n = ∑ k ∈ S, line (translates (a k) (b k) (c k)) n := by
    simp only [line,decomp]
    rw [sum_comm]
  unfold third
  simp only [eq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k hk
  exact (one_shape (a k) (b k) (c k) (r+1)).trans (if_pos (Nat.lt_succ_of_le (cut k hk)))

#print axioms line_dx
#print axioms line_dy
#print axioms reduce_to_line
#print axioms one_shape
#print axioms box_extract
end Geom188
