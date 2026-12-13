import Shell185Limit
namespace Shell185
open Finset
section
variable {R I Ω : Type} [CommRing R] [DecidableEq I]

/-- Finite marginal numerator, no positivity assumption or division. -/
theorem marginal (s : Finset I) (w : Ω → R) (samples : Finset Ω)
    (f : Ω → R) (spin : Ω → I → R) (m : I → R) :
    (∑ x ∈ samples, w x*f x*∏ i ∈ s, (1+spin x i*m i)) =
      ∑ u ∈ s.powerset, (∑ x ∈ samples, w x*f x*∏ i ∈ u, spin x i) *
        ∏ i ∈ u, m i := by
  have a (x : Ω) :
      (∏ i ∈ s, (1+spin x i*m i)) =
      ∑ u ∈ s.powerset, (∏ i ∈ u, spin x i)*∏ i ∈ u, m i := by
    simpa [add_comm,prod_mul_distrib] using
      Finset.prod_add (fun i => spin x i*m i) (fun _ => (1:R)) s
  simp_rw [a,mul_sum,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

theorem centered (s : Finset I) (w : Ω → R) (samples : Finset Ω)
    (f : Ω → R) (spin : Ω → I → R) (m : I → R) (b : R) :
    (∑ x ∈ samples, w x*f x*∏ i ∈ s, (1+spin x i*m i)) -
      b*(∑ x ∈ samples, w x*∏ i ∈ s, (1+spin x i*m i)) =
    ∑ u ∈ s.powerset, ((∑ x ∈ samples, w x*f x*∏ i ∈ u, spin x i) -
        b*(∑ x ∈ samples, w x*∏ i ∈ u, spin x i)) * ∏ i ∈ u, m i := by
  have z := marginal s w samples (fun _ => 1) spin m
  simp only [mul_one] at z
  rw [marginal,z,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Exact identity used between consecutive radii. -/
theorem last (q c U B a b g : R) (m : ℕ)
    (after : a=c+q^(m-1)*U) (before : b=c+q^(m-1)*B)
    (response : U-B=q*g) (pos : 1 ≤ m) :
    a-b=q^m*g := by
  rw [after,before,add_sub_add_left_eq_sub,← mul_sub,response,← mul_assoc,← pow_succ,
    Nat.sub_add_cancel pos]

/-- Background order for the centered two-spin product, in q. -/
theorem pair_bound (u r : ℕ) (many : 3 ≤ u) (diff : u ≤ r+1) :
    4 ≤ u+r := by omega

/-- A four-source state costs at least one extra order on exit.
The input cost was already one. -/
theorem four_bound (u r : ℕ) (nonempty : 1 ≤ u)
    (diff : 2 ≤ r+u) (budget : u+r ≤ 2) :
    (u=1 ∧ r=1) ∨ (u=2 ∧ r=0) := by omega
end
#print axioms marginal
#print axioms centered
#print axioms last
#print axioms pair_bound
#print axioms four_bound
end Shell185
