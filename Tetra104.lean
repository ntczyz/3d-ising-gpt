import Mathlib.Tactic.Ring
import Mathlib.Data.List.Sort
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Tetra104

-- Finite enumeration embedded with strides 1,16,256. The start points lie
-- at 3000 plus their coordinate offsets. Four moves never reach a wrap.
def neighbours (v : Nat) := [v+1,v-1,v+16,v-16,v+256,v-256]
def edge (v w : Nat) := min v w * 10000 + max v w

def paths (target : Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,v,_ => if v=target then [[]] else []
  | k+1,v,seen => (neighbours v).bind fun w =>
    if seen.contains w then [] else
      (paths target k w (w::seen)).map (fun tail => edge v w :: tail)

def fromTo (v w k : Nat) := paths w k v [v]
def pairings := [(3017,3257,3272),(3257,3017,3272),(3272,3017,3257)]

def four (n : Nat) := ((pairings.bind fun (b,c,d) =>
  ([2,4].filter (· < n)).bind fun k =>
    (fromTo 3000 b k).bind fun p =>
      ((fromTo c d (n-k)).filter fun q => p.all (fun e => !q.contains e)).map
        (fun q => (p++q).mergeSort (· ≤ ·))).eraseDups).length

theorem counts : ((fromTo 3000 3017 2).length,(fromTo 3000 3017 4).length,
    four 4,four 6) = (2,16,12,128) := by native_decide

-- This necessary system is inconsistent even with complex constant weights.
theorem incompatible {c : ℂ} (leading : 12=c*4) (next : 128=c*64) : False := by
  have h : (3:ℂ)=c := by linear_combination leading / 4
  rw [←h] at next
  norm_num at next

-- Components of the single-edge graph either contain all four odd
-- terminals together or split them into two pairs. Colorings form a
-- translate of the same cycle space whenever they exist.
theorem together (k : ℕ) : (k:ℤ)-k-k-k = -2*(k:ℤ) := by ring
theorem split_pairs (within cross : ℕ) :
    (within:ℤ)-within-cross-cross= -2*(cross:ℤ) := by ring

theorem tetra_cut_budget (L x y z : ℕ) (hx : 2*L≤x)
    (hy : 2*L≤y) (hz : 2*L≤z) : 6*L≤x+y+z := by omega

theorem witness_bound (p rest : ℕ) :
    (-2:ℤ)*(4*2*(p:ℤ)^3)-(rest:ℤ) ≤ -16*(p:ℤ)^3 := by
  have h : (-2:ℤ)*(4*2*(p:ℤ)^3) = -16*(p:ℤ)^3 := by ring
  rw [h]
  omega

end Tetra104
