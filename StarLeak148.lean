import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace StarLeak148
-- Three edges use at most six distinct labels. The two marked labels
-- are 0 and 1. Products of spins are encoded by symmetric difference.
def edges (m : Nat) : List Nat :=
  (List.range m).bind fun i =>
    ((List.range m).filter (fun j => i<j)).map fun j => 2^i+2^j
def size6 (a : Nat) := ((List.range 6).filter a.testBit).length

def cumulant (v : ℝ) (b c : Nat) :=
  v ^ size6 (3 ^^^ b ^^^ c) -
    v ^ (2+size6 (b ^^^ c)) - v ^ (2+size6 (3 ^^^ c)) -
    v ^ (2+size6 (3 ^^^ b)) + 2*v^6

-- A six-source cumulant vanishes. For four distinct remaining spins,
-- only a common centre of all three different edges survives.
def pattern (b c : Nat) : Bool :=
  let r := size6 (3 ^^^ b ^^^ c)
  let d := [size6 (b ^^^ c),size6 (3 ^^^ c),size6 (3 ^^^ b)]
  if r < 4 then true
  else if 3 &&& b &&& c != 0 then
    r == 4 && d == [2,2,2] && b != c && c != 3 && b != 3
  else (r == 6 && d == [4,4,4]) ||
       (r == 4 && (d == [2,4,4] || d == [4,2,4] || d == [4,4,2]))

theorem patterns : ∀ b ∈ edges 6, ∀ c ∈ edges 6, pattern b c = true := by
  native_decide

theorem surviving (v : ℝ) (b c : Nat) (hb : b ∈ edges 6) (hc : c ∈ edges 6)
    (large : 4 ≤ size6 (3 ^^^ b ^^^ c)) :
    cumulant v b c = if 3 &&& b &&& c != 0 then -2*v^4*(1-v^2) else 0 := by
  have h := patterns b hb c hc
  unfold pattern at h
  rw [if_neg (not_lt.mpr large)] at h
  unfold cumulant
  split <;> rename_i test
  · rw [if_pos test] at h
    simp only [Bool.and_eq_true,beq_iff_eq,List.cons.injEq] at h
    rcases h with ⟨⟨⟨⟨r, d, e, f, _⟩,_⟩,_⟩,_⟩
    rw [r,d,e,f]
    ring
  · rw [if_neg test] at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.cons.injEq] at h
    rcases h with ⟨r,d,e,f,_⟩ | ⟨r,(⟨d,e,f,_⟩ | ⟨d,e,f,_⟩) | ⟨d,e,f,_⟩⟩ <;>
      rw [r,d,e,f] <;> ring

-- For the horizontal square-lattice edge (0,0)--(1,0),
-- label its other neighbours (-1,0),(0,1),(0,-1),(2,0),(1,1),(1,-1).
def arms : List Nat := [1+4,1+8,1+16,2+32,2+64,2+128]
def leaves : List Nat := arms.bind fun b =>
  ((arms.filter fun c => b<c && 3 &&& b &&& c != 0)).map fun c => 3 ^^^ b ^^^ c

theorem square_labels : leaves = [15,23,27,99,163,195] ∧ leaves.Nodup := by
  decide

theorem cavity_weight (v : ℝ) (h : 1-v^2 ≠ 0) :
    (-2*v^4*(1-v^2)) * (1/(1-v^2))^2 = -2*(v^2)^2/(1-v^2) := by
  field_simp
  ring

-- n+2 seams. Two w² insertions and n unperturbed four-spin propagations.
theorem return_weight (u : ℝ) (n : ℕ) :
    (leaves.length:ℝ)*(-2*u^2/(1-u))^2*(u^2)^n =
      u^(n+2) * (24*u^(n+2)/(1-u)^2) := by
  have cnt : leaves.length = 6 := by decide
  rw [cnt]
  simp only [pow_add, pow_mul, div_pow, ← mul_div_assoc]
  ring

-- The contribution at layer distance n is the solution of a double summation.
noncomputable def delayed (u : ℝ) (n : ℕ) :=
  24*(u^(n+2)-u^2+(n:ℝ)*u^2*(1-u))/(1-u)^4
theorem delayed_zero (u : ℝ) : delayed u 0 = 0 ∧ delayed u 1 = 0 := by
  simp [delayed]
  left
  ring
theorem delayed_second (u : ℝ) (h : 1-u ≠ 0) (n : ℕ) :
    delayed u (n+2) - 2*delayed u (n+1) + delayed u n = 24*u^(n+2)/(1-u)^2 := by
  unfold delayed
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_add]
  field_simp
  ring

#print axioms surviving
#print axioms square_labels
#print axioms cavity_weight
#print axioms return_weight
#print axioms delayed_zero
#print axioms delayed_second
end StarLeak148
