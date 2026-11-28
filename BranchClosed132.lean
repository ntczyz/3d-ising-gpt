import BranchPort132
import WalkProduct131

namespace BranchClosed132
open BranchWeight132 BranchSum132 BranchPort132 RodBranch131 PowerSeries TripodFamily131
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

def correction (t : S) :=
  (1+t^3)*(1+t*X^4)^3*((1+t^2*X^2)^3*(1+X^6))⁻¹

theorem correction_gain (t : S) (zero : constantCoeff ℝ t=0) : gain (correction t)=G t := by
  unfold correction G
  simp [gain_mul,inverse_gain,WalkProduct131.gain_pow,constantCoeff_inv,zero]
  abel

theorem G_order {t u : S} (t0 : constantCoeff ℝ t=0) (u0 : constantCoeff ℝ u=0) (j : ℕ)
    (same : (X:S)^j∣t-u) : (X:S)^j∣G t-G u := by
  have o3 : (X:S)^j∣(1+t^3)-(1+u^3) := by
    rw [show (1+t^3)-(1+u^3)=(t-u)*(t^2+t*u+u^2) by ring]
    exact dvd_mul_of_dvd_left same _
  have o2 : (X:S)^j∣(1+t^2*X^2)-(1+u^2*X^2) := by
    rw [show (1+t^2*X^2)-(1+u^2*X^2)=(t-u)*((t+u)*X^2) by ring]
    exact dvd_mul_of_dvd_left same _
  have o1 : (X:S)^j∣(1+t*X^4)-(1+u*X^4) := by
    rw [show (1+t*X^4)-(1+u*X^4)=(t-u)*X^4 by ring]
    exact dvd_mul_of_dvd_left same _
  have h3 := gain_congr (by simp [t0]) (by simp [u0]) j o3
  have h2 := gain_congr (by simp [t0]) (by simp [u0]) j o2
  have h1 := gain_congr (by simp [t0]) (by simp [u0]) j o1
  have total := dvd_add (dvd_sub h3 (dvd_mul_of_dvd_right h2 3)) (dvd_mul_of_dvd_right h1 3)
  convert total using 1
  unfold G
  ring

theorem resummed (n k : ℕ) (hk : k<4*n+10) :
    (∑ a∈Finset.range (n+1), ∑ b∈Finset.range (n+1), ∑ c∈Finset.range (n+1),
       weight k (arms (a+1) (b+1) (c+1)))=coeff ℝ k (gain (correction limitPort)) := by
  rw [sum_physical,cube_gain,correction_gain _ limit_constant]
  have capped := G_order (port_constant (n+1)) limit_constant _ (port_order n (4*n+10) le_rfl)
  have eqn := X_pow_dvd_iff.mp capped k hk
  simpa only [map_sub,sub_eq_zero] using eqn

def contribution (k : ℕ) (t : ℕ × ℕ × ℕ) := weight k (arms (t.1+1) (t.2.1+1) (t.2.2+1))

theorem cutoff (k a b c : ℕ) (low : k<4*(a+b+c)+18) : contribution k (a,b,c)=0 := by
  apply CubicSupport131.cost_cutoff
  change k<CubicSupport131.per (arms (a+1) (b+1) (c+1))
  have p := (build (a+1) (b+1) (c+1)).2
  omega

theorem all_arms (k : ℕ) : HasSum (contribution k) (coeff ℝ k (gain (correction limitPort))) := by
  let r := Finset.range (k+1)
  have vanish (p : ℕ × ℕ × ℕ) (off : p∉r ×ˢ (r ×ˢ r)) : contribution k p=0 := by
    obtain ⟨a,b,c⟩ := p
    simp only [r,Finset.mem_product,Finset.mem_range] at off
    exact cutoff k a b c (by omega)
  have sum := hasSum_sum_of_ne_finset_zero vanish
  rw [Finset.sum_product] at sum
  simp_rw [Finset.sum_product] at sum
  exact (resummed k k (by omega)) ▸ sum

end
end BranchClosed132
