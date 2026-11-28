import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace FKPorts22
open scoped BigOperators

-- Binary tables of boundary spin weights; Walsh coefficients are unnormalized.
@[reducible] def Cube : Nat → Type
  | 0 => ℝ
  | n+1 => Cube n × Cube n
def add : (n : Nat) → Cube n → Cube n → Cube n
  | 0, a,b => a+b
  | n+1, a,b => (add n a.1 b.1,add n a.2 b.2)
def sub : (n : Nat) → Cube n → Cube n → Cube n
  | 0, a,b => a-b
  | n+1, a,b => (sub n a.1 b.1,sub n a.2 b.2)
def dot : (n : Nat) → Cube n → Cube n → ℝ
  | 0, a,b => a*b
  | n+1, a,b => dot n a.1 b.1+dot n a.2 b.2
def walsh : (n : Nat) → Cube n → Cube n
  | 0,a => a
  | n+1,a =>
    (add n (walsh n a.1) (walsh n a.2), sub n (walsh n a.1) (walsh n a.2))

theorem pairSum (n : Nat) (a b c d : Cube n) :
    dot n (add n a b) (add n c d) + dot n (sub n a b) (sub n c d) =
    2*(dot n a c+dot n b d) := by
  induction n with
  | zero => change (a+b)*(c+d)+(a-b)*(c-d)=2*(a*c+b*d); ring
  | succ n ih =>
    simp only [dot,add,sub]
    linarith only [ih a.1 b.1 c.1 d.1, ih a.2 b.2 c.2 d.2]

theorem arbitraryPorts (n : Nat) (a b : Cube n) :
    dot n (walsh n a) (walsh n b) = 2^n * dot n a b := by
  induction n with
  | zero => simp [walsh,dot]
  | succ n ih =>
    simp only [walsh,dot,pairSum,ih,pow_succ]
    ring

-- Sum the independent signs on all FK components of a fixed open-bond sample.
def clusterSigns : List Nat → ℤ
  | [] => 1
  | k::l => clusterSigns l + (if k%2==0 then 1 else -1)*clusterSigns l
theorem fkCharacter (ks : List Nat) :
    clusterSigns ks = if ks.all (fun k => k%2==0) then 2^ks.length else 0 := by
  induction ks with
  | nil => rfl
  | cons k l ih =>
    by_cases h : k%2==0 <;> by_cases u : l.all (fun j => j%2==0) <;>
      (simp [clusterSigns,ih,h,u,pow_succ]; try ring)

-- A lower triangular square matrix with nonzero diagonal has trivial kernel.
theorem triangularKernel (n : Nat) (a : Nat → Nat → ℝ) (x : Nat → ℝ)
    (hi : ∀ i<n, ∀ j<n, i<j → a i j=0) (diag : ∀ i<n, a i i≠0)
    (nullity : ∀ i<n, ∑ j ∈ Finset.range n, a i j*x j = 0) :
    ∀ i<n, x i=0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hin
    have single : (∑ j ∈ Finset.range n, a i j*x j) = a i i*x i := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        rcases lt_or_gt_of_ne hji with h | h
        · rw [ih j h (Finset.mem_range.mp hj),mul_zero]
        · rw [hi i hin j (Finset.mem_range.mp hj) h,zero_mul]
      · intro h
        exact (h (Finset.mem_range.mpr hin)).elim
    exact (mul_eq_zero.mp (single.symm.trans (nullity i hin))).resolve_left (diag i hin)

-- Open parity p of the processed prefix. The final state must be even.
def step (a : ℝ) (p : ℝ × ℝ) := (p.1+a*p.2,a^2*p.1+a*p.2)
theorem combRecurrence (a : ℝ) (p : ℝ × ℝ) :
    (step a (step a p)).1 = (1+a)*(step a p).1-(a-a^3)*p.1 := by
  simp [step]
  ring

-- Independently enumerate one six-port physical tree, tag its odd port mask.
-- Vertex j is a port; vertex 6+j is its neighbor on this wing's spine.
def edges : List (Nat × Nat) :=
  (List.range 5).map (fun j => (6+j,7+j)) ++ (List.range 6).map (fun j => (j,6+j))
def treeCounts := Id.run do
  let mut states : Array (Nat × Nat) := #[(0,0)]
  for (u,v) in edges do
    let old:=states
    for (m,k) in old do states:=states.push (m ^^^ (2^u+2^v),k+1)
  let mut rows:=Array.mkArray 64 (#[] : Array Nat)
  for (m,k) in states do
    if m<64 then rows:=rows.set! m (rows[m]!.push k)
  return rows

def byOrder (n : Nat) := Id.run do
  let mut hist:=Array.mkArray 23 0
  for s in [:64] do
    if ((List.range 6).filter s.testBit).length==n then
      for i in treeCounts[s]! do
        for j in treeCounts[s]! do hist:=hist.set! (i+j) (hist[i+j]!+1)
  return hist
def sparse (terms : List (Nat × Nat)) :=
  terms.foldl (fun a (k,c) => a.set! k c) (Array.mkArray 23 0)
theorem sixPorts :
    byOrder 0 = sparse [(0,1)] ∧
    byOrder 2 = sparse [(6,5),(8,4),(10,3),(12,2),(14,1)] ∧
    byOrder 4 = sparse [(12,6),(14,6),(16,3)] ∧
    byOrder 6 = sparse [(18,1)] := by native_decide
end FKPorts22

namespace FKPorts22
def mass (a : ℝ) : Nat → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => step a (mass a n)

theorem mass_nonneg (a : ℝ) (ha : 0 ≤ a) (n : Nat) :
  0 ≤ (mass a n).1 ∧ 0 ≤ (mass a n).2 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rcases ih with ⟨h₁,h₂⟩
    simp only [mass,step]
    constructor <;> positivity

theorem evenGrowth (a : ℝ) (ha : 0 ≤ a) (n : Nat) :
    (1+a^3)^n ≤ (mass a (2*n)).1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ]
    change _ ≤ (step a (step a (mass a (2*n)))).1
    have he : (step a (step a (mass a (2*n)))).1 =
        (mass a (2*n)).1*(1+a^3)+(mass a (2*n)).2*(a+a^2) := by simp [step]; ring
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_right ih (by positivity))
      (le_add_of_nonneg_right (mul_nonneg (mass_nonneg a ha _).2 (by positivity)))
end FKPorts22
namespace FKPorts22
open scoped BigOperators
theorem gramPositive {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (hw : ∀ i, 0 < w i) (witness : ∃ i, f i ≠ 0) :
    0 < ∑ i, w i*(f i)^2 := by
  obtain ⟨i,hi⟩ := witness
  have hp := mul_pos (hw i) (sq_pos_of_ne_zero hi)
  exact lt_of_lt_of_le hp (Finset.single_le_sum
    (f := fun j => w j * (f j)^2)
    (fun j _ => mul_nonneg (hw j).le (sq_nonneg (f j))) (Finset.mem_univ i))
end FKPorts22
