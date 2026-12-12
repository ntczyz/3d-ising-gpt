import Tropical149
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-! The first subleading inverse-cone channel. Coordinates in the
    finite seed are true Cartesian coordinates. In the unbounded
    paired-shell lemmas we use outward distance on the left. -/
namespace Tropical149Next
open Tropical149
open scoped BigOperators

abbrev Pt := ℤ × ℤ
def origin : Pt := (0,0)
def gap (r : ℤ) : Pt := (1,-r)

-- A choice of output bit determines a unique flip. The only
-- restriction on the output bits lies outside the occupied set.
theorem flip_bijection {I : Type*} (active old next : I → Bool)
    (hold : ∀ i, active i=false → old i=next i) :
    ∃! g : I → Bool, (∀ i, active i=false → g i=false) ∧
      ∀ i, xor (old i) (g i)=next i := by
  refine ⟨fun i => xor (old i) (next i),⟨?_,?_⟩,?_⟩
  · intro i hi
    dsimp
    rw [hold i hi]
    cases next i <;> rfl
  · intro i
    dsimp
    cases old i <;> cases next i <;> rfl
  · intro g hg
    funext i
    have h := hg.2 i
    rw [← h]
    cases old i <;> cases g i <;> rfl

def cell (p : Pt) := min (ab p.1) (ab (p.1-1)) + ab p.2
def disk (r : ℤ) : Finset Pt :=
  (((List.range 8).bind fun i =>
    (List.range 7).map fun j => ((i:ℤ)-3,(j:ℤ)-3)).filter (fun p => cell p ≤ r)).toFinset

def seed : List (Pt × Pt) :=
  [(origin,(-1,0)),((-2,0),(-1,0)),((-2,0),(-3,0)),
    ((-2,0),(-2,-1)),((-2,0),(-2,1)),
    ((0,-2),(0,-3)),((0,-2),(-1,-2)),((0,2),(0,3)),((0,2),(-1,2)),
    ((2,-1),(2,-2)),((2,-1),(3,-1)),((3,0),(4,0)),((3,0),(3,1)),
    ((1,2),(1,3)),((1,2),(2,2))]

def first : Finset Pt := (seed.map Prod.fst).toFinset
def last : Finset Pt := (seed.map Prod.snd).toFinset
def before : Finset Pt := (disk 2).erase origin |>.erase (gap 2)
def after : Finset Pt := (disk 3).erase (gap 2) |>.erase (gap 3)
def toggle (s : Finset Pt) (p : Pt) := if p ∈ s then s.erase p else insert p s
def run (s : Finset Pt) := seed.foldl (fun u e => toggle (toggle u e.1) e.2) s

theorem third_step :
    seed.length=15 ∧ seed.Nodup ∧
    (∀ e ∈ seed, near e.1 e.2) ∧
    first ∩ last = ∅ ∧ first \ before = {origin} ∧ last ∩ before = {(-1,0)} ∧
    before.card = 16 ∧ (before \ (first ∪ last)).card=9 ∧
    run before = after ∧ after.card=30 ∧ first ⊆ after ∧ before ⊆ after := by
  unfold near
  native_decide

-- Delete a negative odd coordinate -k from an odd-radius shell.
-- The two remaining segments admit consecutive pairings.
theorem lengths (s k : ℤ) (sodd : s%2=1) (kodd : k%2=1)
    (lo : 1≤k) (hi : k≤s-2) :
    0 ≤ s-k ∧ (s-k)%2=0 ∧ 0≤s+k ∧ (s+k)%2=0 := by omega

theorem pair (s y : ℤ) (hs : 2≤s) (lo : -s≤y) (hi : y<s) :
    1-s ≤ par y ∧ par y ≤ s-1 ∧
    near (site (s-1) (par y)) (site s y) ∧
    near (site (s-1) (par y)) (site s (y+1)) := by
  by_cases h : y<0
  · have h' : ab (y+1) = -(y+1) := by unfold ab; split <;> omega
    simp only [near,site,par,if_pos h,h']
    unfold ab
    split_ifs <;> omega
  · have h' : ab (y+1) = y+1 := by unfold ab; split <;> omega
    simp only [near,site,par,if_neg h,h']
    unfold ab
    split_ifs <;> omega

theorem gap_pair (r : ℤ) :
    near (gap r) (gap (r-1)) ∧ near (gap r) (gap (r+1)) := by
  simp only [near,gap,ab]
  split_ifs <;> omega

theorem missed_parent (r j a : ℤ) (odd : r%2=1) (jo : j%2=1)
    (pos : 1≤j) (hi : j≤r) :
    -j ≠ 1-(r+3) ∧ -j ≠ par (1-(r+3)+2*a) := by
  unfold par
  split_ifs <;> omega

-- At the last step, both choices join the earlier missing site b
-- to one new point. The chosen parent is distinct from all others.
theorem restore (r j e : ℤ) (pos : 1≤j) (hi : j≤r) (bit : e=0 ∨ e=1) :
    near (site (r+3) (-j-e)) (site (r+2) (-j)) ∧
    near (site (r+3) (-j-e)) (site (r+4) (-j-2*e)) ∧
    (-j-e) ≥ -(r+3) ∧ (-j-e) ≤ r+3 ∧
    ∀ y : ℤ, y+1 < -j-2*e ∨ -j-2*e<y → par y ≠ -j-e := by
  refine ⟨?_,?_,by omega,by omega,?_⟩
  · simp only [near,site,ab]
    split_ifs <;> omega
  · simp only [near,site,ab]
    split_ifs <;> omega
  · intro y hy
    unfold par
    split_ifs <;> omega

def routeCount : ℕ → ℕ
  | 0 => 1
  | n+1 => (3+4*n+1)*routeCount n

theorem branches (n : ℕ) : routeCount n = 4^n * n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [routeCount,ih,Nat.factorial_succ,pow_succ]
    ring

theorem factorial_block (p k : ℕ) : p^k ≤ (p+k).factorial := by
  induction k with
  | zero => simpa using Nat.factorial_pos p
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,pow_succ,mul_comm (p^k)]
    exact Nat.mul_le_mul (by omega) ih

theorem supergeometric (B N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ B^k < routeCount k := by
  let p := B^2+N+1
  refine ⟨p+p,by omega,?_⟩
  rw [branches,show B^(p+p)=(B^2)^p by rw [← pow_mul,two_mul]]
  have lt : (B^2)^p < p^p := Nat.pow_lt_pow_left (by omega) (by omega)
  exact lt.trans_le ((factorial_block p p).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

theorem relative (P E n : ℕ) (M : ℕ)
    (witness : 2^P * routeCount n ≤ M) :
    (4^n*n.factorial) * (4*2^P*E) ≤ (2*M)*(2*E) := by
  rw [← branches]
  calc
    _ = (2^P*routeCount n) * (4*E) := by ring
    _ ≤ M * (4*E) := Nat.mul_le_mul_right _ witness
    _ = _ := by ring

-- First variation of the normalized third multiplicative difference.
theorem linear_variation (x y z w : ℝ) :
    (w + 3*y) - (3*z + x) = w - 3*z + 3*y - x := by ring

theorem distinct_order (k l a b : ℕ) (same : k+a=l+b) (different : k≠l) :
    a≠b := by omega


-- After division by the nonzero normal derivative, a bounded
-- multiplier and an exponential inhomogeneity still give only
-- exponential growth. Apply this to each successive difference too.
theorem iterate_bound (a : ℕ → ℝ) (B C M : ℝ) (b0 : 0≤B) (c0 : 1≤C)
    (m0 : 1≤M) (init : |a 0|≤M)
    (step : ∀ n, |a (n+1)| ≤ B*|a n| + C^n) :
    ∀ n, |a n| ≤ M*(B+C)^n := by
  intro n
  induction n with
  | zero => simpa using init
  | succ n ih =>
    have cp : 0≤C := zero_le_one.trans c0
    have pm : C^n ≤ (B+C)^n :=
      pow_le_pow_left cp (le_add_of_nonneg_left b0) n
    have a1 : 1≤M*C := one_le_mul_of_one_le_of_one_le m0 c0
    have b : C^n ≤ M*C*(B+C)^n :=
      pm.trans (le_mul_of_one_le_left (pow_nonneg (add_nonneg b0 cp) n) a1)
    refine (step n).trans ((add_le_add (mul_le_mul_of_nonneg_left ih b0) b).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem retained_ordinary (s : ℕ) (h : 2≤s) :
    (2*s^2-2) - (2*s+1) + (2*s+1) = 2*s^2-2 := by
  have b : 2*s+1 ≤ 2*s^2-2 := by
    have aux : 2*s ≤ s*s := Nat.mul_le_mul_right s h
    rw [sq]
    omega
  exact Nat.sub_add_cancel b

#print axioms iterate_bound
#print axioms retained_ordinary

#print axioms flip_bijection
#print axioms third_step
#print axioms lengths
#print axioms pair
#print axioms gap_pair
#print axioms missed_parent
#print axioms restore
#print axioms branches
#print axioms supergeometric
#print axioms relative
#print axioms linear_variation
#print axioms distinct_order
end Tropical149Next
