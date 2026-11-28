import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CumulDim101

-- Each used transverse coordinate requires at least two traversals.
theorem axes_bound (a : List ℕ) (h : ∀ k∈a, 2≤k) : 2*a.length≤a.sum := by
  induction a with
  | nil => decide
  | cons k a ih =>
      have kh := h k (by simp)
      have rest := ih (fun i hi => h i (by simp [hi]))
      simp only [List.length_cons,List.sum_cons]
      omega

-- Boolean-lattice inversion in exactly the two transverse axes of Z^3.
theorem dimension_difference {R : Type*} [CommRing R] (single pure mixed : R) :
    (pure+2*single+mixed) - 2*(pure+single) + pure = mixed := by ring

abbrev Point := ℤ × ℤ × ℤ
def move (p v : Point) : Point := (p.1+v.1,p.2.1+v.2.1,p.2.2+v.2.2)
def steps : List Point := [(1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def selfAvoids : List Point → Point → List Point → Bool
  | [],p,_ => p==(1,0,0)
  | e::es,p,seen =>
    let v := move p e
    !seen.contains v && selfAvoids es v (v::seen)

-- First two-axis correction for one neighboring pair. With exactly four
-- units of excess, one positive axial step and all four signed transverse
-- unit steps are forced. Enumerate by permutations of the distinct steps.
theorem mixed_five_paths :
    (steps.permutations.filter (fun s => selfAvoids s (0,0,0) [(0,0,0)])).length=32 :=
  by native_decide

-- Encode each ± transverse pair by toggling one bit. Before/after its
-- two occurrences that coordinate is 0, and between them it is a fixed
-- nonzero sign. The axial bit is toggled just once.
def safe : List ℕ → ℕ → List ℕ → Bool
  | [],_,_ => true
  | i::is,v,seen =>
    let q := v ^^^ (1 <<< i)
    !seen.contains q && safe is q (q::seen)

def words (a : ℕ) : ℕ :=
  let labels := (List.range (2*a+1)).permutations
  (labels.filter fun l => safe (l.map fun i => if i=0 then 0 else (i+1)/2) 0 [0]).length

-- Input places remain distinguishable, giving signed steps directly.
theorem three_axes : [0,1,2,3].map words=[1,2,32,1296] := by native_decide

def chords (n : ℕ) := Id.run do
  let mut c : Array ℕ := #[0,1]
  for m in [2:n+1] do
    let a := ((List.range m).map (fun k => c[k]! * c[m-k]?.getD 0)).sum
    c := c.push ((m-1)*a)
  return c[n]!

theorem stein_check : (List.range 4).all (fun a =>
    words a == 2^a*a.factorial*chords (a+1)) = true := by native_decide

end CumulDim101
