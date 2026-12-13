import Shell186Valued

namespace Temp186
open MovingPole148 Finset PowerSeries
open scoped BigOperators
noncomputable section
variable {R I : Type*} [CommRing R] [DecidableEq I] [Fintype I]

/-- With N = L + d and L > N/2, at most one index can reach L.
    No common starting order for any two gradients is imposed. -/
theorem large_index (p : Relation R I) (f : I → PowerSeries R)
    (L d : ℕ) (hd : d < L) :
    coeff R (L+d) (ev f p) =
      coeff R (L+d) (ev (fun i => f i - X^L * tail (f i) L) p) +
      ∑ i, ∑ a ∈ antidiagonal d,
        coeff R a.1 (grad f p i) * coeff R (L+a.2) (f i) := by
  let v := fun i => tail (f i) L
  obtain ⟨r,hr⟩ := expand f v (X^L) p
  change _ = coeff R (L+d) (ev (fun i => f i - X^L * v i) p) + _
  rw [Nat.add_comm L d,hr,← pow_mul,map_add,map_sub,coeff_X_pow_mul,coeff_X_pow_mul',
      if_neg (by omega),add_zero,gradient,map_sum]
  simp only [coeff_mul,v,tail,coeff_mk]
  ring

/-- The actual Taylor coefficient is the sum of the two real
    parity components at a fixed value of the distance weight. -/
theorem parity (f : ℕ → ℝ) (z : ℝ) (N : ℕ) :
    (∑ i ∈ range (2*N), f i*z^i) =
      (∑ i ∈ range N, f (2*i)*(z^2)^i) +
        z*(∑ i ∈ range N, f (2*i+1)*(z^2)^i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ,pow_succ,pow_mul]
    ring

#print axioms large_index
#print axioms parity
end
end Temp186
