import Shell183ODE

namespace Shell183
open Filter Real Finset
open scoped Topology
noncomputable section
def Jet (L : ℝ) (v : ℕ → ℝ → ℝ) : Prop :=
  (∀ j, Tendsto (v j) atTop (𝓝 0)) ∧
  (∀ j x, L ≤ x → HasDerivAt (v j) (v (j+1) x) x)

theorem jet_sum {L : ℝ} {v : ℕ → ℝ → ℝ} (h : Jet L v) (s : Finset ℕ) (a : ℕ → ℝ) :
    Jet L (fun j x => ∑ i ∈ s, a i * v (i+j) x) := by
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro _
      simp
    · intro j x _
      simpa using (hasDerivAt_const x (0:ℝ))
  | @insert i s hi ih =>
    constructor
    · intro j
      simpa [sum_insert hi] using ((h.1 (i+j)).const_mul (a i)).add (ih.1 j)
    · intro j x hx
      simpa only [sum_insert hi, Nat.add_assoc] using
        ((h.2 (i+j) x hx).const_mul (a i)).add (ih.2 j x hx)

/-- Excludes any normalized constant-coefficient differential operator
D^k(1 + D sum_i a_i D^i) with an exponentially small residual. -/
theorem noODE {L c : ℝ} {v : ℕ → ℝ → ℝ} (h : Jet L v) (hc : 0 < c)
    (low : ∀ x, L ≤ x → c ≤ x*v 0 x)
    (k : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) :
    ¬ ∀ x, L ≤ x →
      |v k x + ∑ i ∈ s, a i * v (i+(k+1)) x| ≤ M*exp (-x) := by
  intro err
  let J := fun j x => ∑ i ∈ s, a i * v (i+j) x
  have w : Jet L J := jet_sum h s a
  let H := fun (j : ℕ) (x : ℝ) => (-1:ℝ)^j * (v j x + J (j+1) x)
  have z : ∀ j, Tendsto (H j) atTop (𝓝 0) := by
    intro j
    simpa [H] using ((h.1 j).add (w.1 (j+1))).const_mul ((-1:ℝ)^j)
  have d : ∀ j x, L ≤ x → HasDerivAt (H j) (-H (j+1) x) x := by
    intro j x hx
    have hd := ((h.2 j x hx).add (w.2 (j+1) x hx)).const_mul ((-1:ℝ)^j)
    simpa [H,pow_succ] using hd
  have hk : ∀ x, L ≤ x → H k x ≤ M*exp (-x) := by
    intro x hx
    apply (le_abs_self _).trans
    simpa [H,abs_mul,abs_pow,J] using err x hx
  have small := descend k H M L z d hk
  refine dyadic (J 0) (v 0) c M L hc (w.1 0) low ?_
  intro x hx
  refine ⟨_, ?_, w.2 0 x hx⟩
  simpa [H,add_comm] using small x hx

/-- It suffices to have the return-probability comparison for large x. -/
theorem from_return {L c C : ℝ} {v : ℕ → ℝ → ℝ} (h : Jet L v)
    (hc : 0 < c) (hC : 0 < C)
    (bounds : ∀ x, L ≤ x → ∃ B, 0 < B ∧ 0 < x ∧
      c*x ≤ B ∧ B ≤ C*x ∧ C*x*exp (-x) ≤ 1 ∧
      1/B-exp (-x)/3 ≤ 2*v 0 x ∧ v 0 x ≤ 4*(1/B-exp (-x)/3))
    (k : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) :
    ¬ ∀ x, L ≤ x →
      |v k x + ∑ i ∈ s, a i * v (i+(k+1)) x| ≤ M*exp (-x) := by
  apply noODE h (show 0 < 1/(3*C) by positivity) _ k s a M
  intro x hx
  obtain ⟨B,p,r,g,b,t,d,e⟩ := bounds x hx
  exact (gap_bound B _ _ _ _ _ p r g b hc hC (exp_pos _).le t d e).1

end
#print axioms jet_sum
#print axioms noODE
#print axioms from_return
end Shell183
