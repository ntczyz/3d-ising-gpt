import Contact210
namespace Contact210
variable {R : Type} [CommRing R] {z w : R} {m k n : ℕ}

/-- Compressed histories include unfinished prefixes. The indices
    record source pairs at entry, number of paid events, total
    number of Green propagators and the accumulated product. -/
inductive History (z : R) : ℕ → ℕ → ℕ → R → Prop where
  | stop (m : ℕ) (w : R) : History z m 0 0 w
  | hit {m k n : ℕ} {w : R} (g : R)
      (rest : History z m k n w) :
      History z (m+1) k (n+1) (g*w)
  | pay {m j k n : ℕ} {w : R} (g b : R) (bound : j ≤ m+3)
      (rest : History z j k n w) :
      History z (m+1) (k+1) (n+1) (g*(2*z^2*b)*w)

theorem census (h : History z m k n w) :
    n ≤ m+3*k ∧ (2*z^2)^k ∣ w := by
  induction h with
  | stop => simp
  | hit g _ ih =>
    refine ⟨by omega,dvd_mul_of_dvd_right ih.2 g⟩
  | @pay m j k n w g b hj _ ih =>
    obtain ⟨c,hc⟩ := ih.2
    refine ⟨by omega,g*b*c,?_⟩
    rw [hc,pow_succ]
    ring

theorem split_price (h : History z m k n w) :
    (2:R)^k ∣ w ∧ z^(2*k) ∣ w := by
  have d := (census h).2
  rw [mul_pow,←pow_mul] at d
  exact ⟨(dvd_mul_right _ _).trans d,(dvd_mul_left _ _).trans d⟩

theorem cutoff {r : ℕ} (h : History z m k n w) (hr : r≤k)
    (dead : (2:R)^r=0 ∨ z^(2*r)=0) : w=0 := by
  obtain ⟨ha,hb⟩ := split_price h
  rcases dead with e|e
  · have d := (pow_dvd_pow (2:R) hr).trans ha
    rw [e] at d
    exact zero_dvd_iff.mp d
  · have d := (pow_dvd_pow z (Nat.mul_le_mul_left 2 hr)).trans hb
    rw [e] at d
    exact zero_dvd_iff.mp d

theorem stop_cost (h : History z m k n w) {r : ℕ} (hwide : n > m+3*r) :
    r < k := by
  have := (census h).1
  omega

#print axioms census
#print axioms split_price
#print axioms cutoff
#print axioms stop_cost
end Contact210
