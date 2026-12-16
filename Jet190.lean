import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! One round, two colours. The local factor of a backward spin
history retaining its own vertex has order at least two. Site counts
give a lower bound even if several neighbouring factors collide. -/
namespace Jet190
open Finset
open scoped BigOperators

section
variable {R : Type*} [CommRing R]
theorem first (t : R) (d : ℕ) : t ∣ (1+t)^d-1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+(1+t)^d, ?_⟩
    rw [pow_succ]
    linear_combination hu

theorem second (t : R) (d : ℕ) : t^2 ∣ (1+t)^d+(1-t)^d-2 := by
  induction d with
  | zero => exact ⟨0,by ring⟩
  | succ d ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨a,ha⟩ := first t d
    obtain ⟨b,hb⟩ := first (-t) d
    rw [←sub_eq_add_neg] at hb
    refine ⟨u+a+b, ?_⟩
    rw [pow_succ,pow_succ]
    linear_combination hu+t*ha-t*hb

def stay (t : R) (d : ℕ) := 2*((1+t)^d)^2-3*(1+t)^d+(1-t)^d
theorem double_zero (t : R) (d : ℕ) : t^2 ∣ stay t d := by
  obtain ⟨u,hu⟩ := first t d
  obtain ⟨z,hz⟩ := second t d
  refine ⟨2*u^2+z,?_⟩
  unfold stay
  linear_combination 2*((1+t)^d-1+t*u)*hu+hz

theorem keep_cost {I : Type*} [DecidableEq I] (t : R) (d : ℕ) (B : Finset I) (ev : B.card%2=0) :
    t^2 ∣ (if B=∅ then stay t d else
      -(3*(1+t)^d-(1-t)^d)*(-t)^B.card) := by
  split
  · exact double_zero _ _
  · rename_i h
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have lo : 2 ≤ B.card := by omega
    apply dvd_mul_of_dvd_right
    rw [neg_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow t lo) _

theorem scaled (u t q : R) (d : ℕ) (e : (1+t)*q=1-t)
    (norm : (1+t)^d*u=1) :
    ((1+t)^d)^2*(2-(3-q^d)*u) = stay t d := by
  have p := congrArg (fun z : R => z^d) e
  dsimp only at p
  rw [mul_pow] at p
  unfold stay
  linear_combination p - (1+t)^d*(3-q^d)*norm
end

/-- At one half-update, each active spin either leaves with cost >=1
or stays with cost >=2. The only same-colour sites later are the
retained ones. An even, nonconstant next mask needs at least two sites. -/
theorem local_order {a k cost : ℕ} (step : cost ≥ a+k) {b : ℕ}
    (survive : 2 ≤ b+k) : 2+a ≤ cost+b := by omega

theorem history (active kept cost : ℕ → ℕ)
    (m : ℕ) (paid : ∀ i, i<m → active i+kept i ≤ cost i)
    (survive : ∀ i, i<m → 2 ≤ active (i+1)+kept i) :
    2*m+active 0 ≤ (∑ i ∈ range m,cost i)+active m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have t := ih (fun i h => paid i (by omega)) (fun i h => survive i (by omega))
    have e := local_order (paid m (by omega)) (survive m (by omega))
    rw [sum_range_succ]
    omega

theorem edge (active kept cost : ℕ → ℕ) (r : ℕ)
    (one : active 0=1) (paid : ∀ i, i<2*(r+1) → active i+kept i ≤ cost i)
    (survive : ∀ i, i<2*r+1 → 2 ≤ active (i+1)+kept i) :
    4*r+3 ≤ ∑ i ∈ range (2*(r+1)),cost i := by
  have e := history active kept cost (2*r+1) (fun i h => paid i (by omega)) survive
  have z := paid (2*r+1) (by omega)
  rw [show 2*(r+1)=2*r+1+1 by omega,sum_range_succ]
  omega

#print axioms first
#print axioms second
#print axioms double_zero
#print axioms keep_cost
#print axioms scaled
#print axioms local_order
#print axioms history
#print axioms edge
end Jet190
