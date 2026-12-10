import Saturated135
import Mathlib.RingTheory.PowerSeries.Derivative

namespace SaturatedSpin135
open PowerSeries

/-- A finite spin source is inserted once at each odd site. If a sign moment
survives parity, its effective degree still belongs to the cubic table. -/
theorem source_degree (d s : ℕ) (hd : d ≤ 6) (hs : s ≤ 1)
    (parity : (d+s)%2 = 0) :
    d+s = 0 ∨ d+s = 2 ∨ d+s = 4 ∨ d+s = 6 := by omega

theorem source_congruence (s : ℕ) : (16 : ℤ) ∣ 1 - (-15 : ℤ)^s := by
  obtain ⟨k,h⟩ := Saturated135.first_mark s
  exact ⟨(s:ℤ) - 16*k, by rw [h]; ring⟩

/-- Even positive powers bring one extra binary digit on differentiation. -/
theorem derivative_gain (F : PowerSeries ℤ)
    (h128 : ∀ k : ℕ, 0 < k → 128 ∣ coeff ℤ k F)
    (evenOnly : ∀ k : ℕ, k%2 = 1 → coeff ℤ k F = 0) (n : ℕ) :
    256 ∣ coeff ℤ n (derivative ℤ F) := by
  rw [coeff_derivative]
  by_cases h : (n+1)%2 = 1
  · simp [evenOnly _ h]
  · obtain ⟨a,ha⟩ := h128 (n+1) (Nat.succ_pos _)
    have eq : n+1 = 2*((n+1)/2) := by omega
    have castEq : (n:ℤ)+1 = 2*(((n+1)/2:ℕ):ℤ) := by exact_mod_cast eq
    exact ⟨a*(((n+1)/2:ℕ):ℤ), by rw [ha,castEq]; ring⟩

theorem energy_first_terms :
    128*12 = (3:ℤ)*512 ∧ 3456*14-128*12 = (3:ℤ)*15616 ∧
    (15616:ℤ)%512 = 256 := by decide

#print axioms source_degree
#print axioms source_congruence
#print axioms derivative_gain
#print axioms energy_first_terms
end SaturatedSpin135
