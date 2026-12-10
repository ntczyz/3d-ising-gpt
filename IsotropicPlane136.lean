import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace IsotropicPlane136
open scoped BigOperators

def hits (a b c : ℕ) : ℕ :=
  (if a=1 then 1 else 0) + (if b=1 then 1 else 0) + (if c=1 then 1 else 0)

def countWeight (m : ℕ) : ℤ := m.choose 1 - (m.choose 2 : ℤ) + (m.choose 3 : ℤ)

theorem hits_weight (a b c : ℕ) :
    countWeight (hits a b c) = if a=1 ∨ b=1 ∨ c=1 then 1 else 0 := by
  by_cases ha : a=1 <;> by_cases hb : b=1 <;> by_cases hc : c=1 <;>
    simp [hits,ha,hb,hc,countWeight,Nat.choose]

/-- A zero-coordinate cell has already been counted. On the interior, each
single face, double intersection and triple intersection is counted once. -/
theorem low_union (a b c : ℕ) :
    (if min a (min b c) ≤ 1 then (1:ℤ) else 0) =
      (if a=0 ∨ b=0 ∨ c=0 then 1 else 0) +
      (if 0<a ∧ 0<b ∧ 0<c then countWeight (hits a b c) else 0) := by
  rw [hits_weight]
  by_cases h : a=0 ∨ b=0 ∨ c=0
  · have hm : min a (min b c) ≤ 1 := by omega
    have hpos : ¬(0<a ∧ 0<b ∧ 0<c) := by omega
    simp [hm,h,hpos]
  · have hp : 0<a ∧ 0<b ∧ 0<c := by omega
    have hm : min a (min b c) ≤ 1 ↔ a=1 ∨ b=1 ∨ c=1 := by omega
    simp [hm,h,hp]

/-- For unrestricted one-slices B1 and unrestricted axial rows R01,R11,
subtract the two zero-coordinate edges on a single face and restore their
common constant; likewise remove the zero coordinate from a two-face row. -/
theorem merged_formula {F : Type*} [CommRing F] (x Q0 B1 R01 R11 c001 c011 c111 : F) :
    Q0 + 3*x*(B1-2*R01+c001) - 3*x^2*(R11-c011) + x^3*c111 =
    Q0 + 3*x*B1 - 6*x*R01 + 3*x*c001 - 3*x^2*R11 + 3*x^2*c011 + x^3*c111 := by ring

theorem remove_zero (s : Finset ℕ) (h : 0∈s) (u : ℕ → ℝ) :
    (∑ i ∈ s.erase 0, u i) = (∑ i ∈ s, u i) - u 0 :=
  eq_sub_of_add_eq (Finset.sum_erase_add s u h)

theorem remove_zero_axes (s : Finset ℕ) (h : 0∈s) (u : ℕ → ℕ → ℝ)
    (axes : ∀ i, u i 0 = u 0 i) :
    (∑ i ∈ s.erase 0, ∑ j ∈ s.erase 0, u i j) =
    (∑ i ∈ s, ∑ j ∈ s, u i j) - 2*(∑ i ∈ s, u 0 i) + u 0 0 := by
  simp_rw [remove_zero s h, Finset.sum_sub_distrib,axes]
  ring

def sum3 (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a b c

private theorem cycle (s : Finset ℕ) (g : ℕ → ℕ → ℕ → ℝ) :
    sum3 s (fun a b c => g b c a) = sum3 s g := by
  unfold sum3
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

private theorem singleLayer (s : Finset ℕ) (hs : 1∈s) (f : ℕ → ℕ → ℕ → ℝ) :
    sum3 s (fun a b c => if a=1 then f a b c else 0) =
    ∑ b ∈ s, ∑ c ∈ s, f 1 b c := by
  unfold sum3
  apply (Finset.sum_eq_single 1 ?_ ?_).trans
  · simp
  · intro a _ ha
    simp [ha]
  · exact fun h => False.elim (h hs)

/-- Summed face formula on the strictly positive index cube (or any single
finite common index set containing 1). The third coordinate can never be
discarded from both one- and two-face terms without the final corner. -/
theorem summed_faces (s : Finset ℕ) (hs : 1∈s) (f : ℕ → ℕ → ℕ → ℝ)
    (cyc : ∀ a b c, f b c a = f a b c) :
    sum3 s (fun a b c => if a=1 ∨ b=1 ∨ c=1 then f a b c else 0) =
       3*(∑ b ∈ s, ∑ c ∈ s, f 1 b c) - 3*(∑ c ∈ s, f 1 1 c) + f 1 1 1 := by
  let S := fun a b c => if a=1 then f a b c else 0
  let D := fun a b c => if a=1 ∧ b=1 then f a b c else 0
  let T := fun a b c => if a=1 ∧ b=1 ∧ c=1 then f a b c else 0
  have cell (a b c : ℕ) : (if a=1 ∨ b=1 ∨ c=1 then f a b c else 0) =
      S a b c + S b c a + S c a b - D a b c - D b c a - D c a b + T a b c := by
    by_cases ha : a=1 <;> by_cases hb : b=1 <;> by_cases hc : c=1 <;>
      simp only [S,D,T,cyc b c a,cyc a b c] <;> simp [ha,hb,hc]
  have split : sum3 s (fun a b c => if a=1 ∨ b=1 ∨ c=1 then f a b c else 0) =
      sum3 s S + sum3 s (fun a b c => S b c a) + sum3 s (fun a b c => S c a b) -
        sum3 s D - sum3 s (fun a b c => D b c a) - sum3 s (fun a b c => D c a b) +
        sum3 s T := by
    simp only [sum3,cell,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have cycle2 (g : ℕ → ℕ → ℕ → ℝ) : sum3 s (fun a b c => g c a b) = sum3 s g :=
    (cycle s (fun a b c => g b c a)).trans (cycle s g)
  have ds : sum3 s D = ∑ c ∈ s, f 1 1 c := by
    change sum3 s (fun a b c => if a=1 ∧ b=1 then f a b c else 0) = _
    simp only [ite_and]
    rw [singleLayer s hs]
    apply (Finset.sum_eq_single 1 ?_ ?_).trans
    · simp
    · intro b _ hb; simp [hb]
    · exact fun h => False.elim (h hs)
  have ts : sum3 s T = f 1 1 1 := by
    change sum3 s (fun a b c => if a=1 ∧ b=1 ∧ c=1 then f a b c else 0) = _
    simp only [ite_and]
    rw [singleLayer s hs]
    apply (Finset.sum_eq_single 1 ?_ ?_).trans
    · simp [hs]
    · intro b _ hb; simp [hb]
    · exact fun h => False.elim (h hs)
  rw [split, cycle s S, cycle2 S, cycle s D, cycle2 D, ds, ts, singleLayer s hs f]
  ring

theorem sum_sq_le {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, f i^2) ≤ (∑ i ∈ s,f i)^2 := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

theorem orbit_point {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (v : I) (q : Fin 4 ↪ I)
    (hs : ∀ k, q k ∈ s) (hq : ∀ k, f (q k) = f v) : 4*f v ≤ ∑ i ∈ s, f i := by
  let orbit := Finset.univ.map q
  have sub : orbit ⊆ s := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
    exact hs k
  have smaller := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => hf i hi)
  have eq : (∑ i ∈ orbit, f i) = 4*f v := by simp [orbit,hq,nsmul_eq_mul]
  rwa [eq] at smaller

def images (x y : ℤ) : Fin 4 → ℤ × ℤ := ![(x,y),(-y,x),(-x,-y),(y,-x)]

theorem images_injective (x y : ℤ) (h : (x,y) ≠ (0,0)) : Function.Injective (images x y) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [images] at hij ⊢ <;>
    exfalso <;> apply h <;> apply Prod.ext <;> dsimp <;> omega

theorem orbit_sq_le {I : Type*} (s : Finset I) (f : I → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hm : ∀ i ∈ s, 4*f i ≤ ∑ j ∈ s, f j) :
    4*(∑ i ∈ s, f i^2) ≤ (∑ i ∈ s,f i)^2 := by
  rw [Finset.mul_sum,pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (hm i hi) (hf i hi)
  nlinarith only [h]

/-- The right hand side uses the whole pointwise two-point tail, hence this
estimate is independent of finite-tail cardinality. -/
theorem saw_half_sq {I : Type*} (s : Finset I) (f : I → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (t : ℝ) (R : ℕ)
    (hsaw : ∑ i ∈ s, f i ≤ (4/3:ℝ)*(3*t)^(R+1)/(1-3*t)) :
    (∑ i ∈ s, f i^2)/2 ≤ (8/9:ℝ)*(3*t)^(2*(R+1))/(1-3*t)^2 := by
  have mass := Finset.sum_nonneg hf
  have hs := (sum_sq_le s f hf).trans (pow_le_pow_left mass hsaw 2)
  calc
    _ ≤ ((4/3:ℝ)*(3*t)^(R+1)/(1-3*t))^2/2 := by linarith
    _ = _ := by rw [div_pow,mul_pow, mul_comm 2 (R+1),pow_mul]; ring

theorem saw_orbit_half_sq {I : Type*} (s : Finset I) (f : I → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hm : ∀ i ∈ s, 4*f i ≤ ∑ j ∈ s, f j) (t : ℝ) (R : ℕ)
    (hsaw : ∑ i ∈ s, f i ≤ (4/3:ℝ)*(3*t)^(R+1)/(1-3*t)) :
    (∑ i ∈ s, f i^2)/2 ≤ (2/9:ℝ)*(3*t)^(2*(R+1))/(1-3*t)^2 := by
  have mass := Finset.sum_nonneg hf
  have hs := (orbit_sq_le s f hf hm).trans (pow_le_pow_left mass hsaw 2)
  calc
    _ ≤ ((4/3:ℝ)*(3*t)^(R+1)/(1-3*t))^2/8 := by linarith
    _ = _ := by rw [div_pow,mul_pow,mul_comm 2 (R+1),pow_mul]; ring

#print axioms hits_weight
#print axioms low_union
#print axioms merged_formula
#print axioms remove_zero_axes
#print axioms summed_faces
#print axioms sum_sq_le
#print axioms orbit_point
#print axioms images_injective
#print axioms orbit_sq_le
#print axioms saw_half_sq
#print axioms saw_orbit_half_sq
end IsotropicPlane136
