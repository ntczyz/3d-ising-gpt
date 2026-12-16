import Pivot206

namespace Cubic206
noncomputable section

/-- A multiplicative filtration by vector spaces. Addition costs the larger
    of the two budgets. No bound on the number of summands is needed. -/
structure Cost (R : Type) [Field R] where
  W : ℕ → Set R
  mono : ∀ {a b}, a ≤ b → W a ⊆ W b
  zero : ∀ n, (0 : R) ∈ W n
  one : (1 : R) ∈ W 0
  add : ∀ {a} {x y : R}, x ∈ W a → y ∈ W a → x + y ∈ W a
  mul : ∀ {a b} {x y : R}, x ∈ W a → y ∈ W b → x * y ∈ W (a + b)

variable {R : Type} [Field R]

theorem Cost.power (C : Cost R) {x : R} {w : ℕ}
    (hx : x ∈ C.W w) (j : ℕ) : x^j ∈ C.W (j*w) := by
  induction j with
  | zero => simpa using C.one
  | succ j ih =>
    rw [pow_succ,Nat.succ_mul]
    exact C.mul ih hx

theorem split_order {m b z : ℕ} (hm : b ≤ m) (hz : 0 < z) (hz' : z ≤ b) :
    ∃ k t, k*z + t = m ∧ b ≤ t ∧ t ≤ 2*b := by
  refine ⟨(m-b)/z,b + (m-b)%z,?_⟩
  have h := Nat.mod_add_div' (m-b) z
  have h' := Nat.mod_lt (m-b) hz
  omega

theorem digit_cost {k w z d : ℕ} (hd : 0 < d)
    (hw : d^2 * w ≤ 48*z) (hk : k*z ≤ 39*d^3) : k*w ≤ 1872*d := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
  calc
    d^2 * (k*w) = k*(d^2*w) := by ring
    _ ≤ k*(48*z) := Nat.mul_le_mul_left _ hw
    _ = 48*(k*z) := by ring
    _ ≤ 48*(39*d^3) := Nat.mul_le_mul_left _ hk
    _ = d^2 * (1872*d) := by ring

/-- Division at infinity. A single high-pole element and pivots in a
    window represent every regular element up to the larger cutoff. -/
theorem Place.fill (P : Place R) (C : Cost R) {d c w : ℕ} {z : R}
    (hd : 0 < d) (hz : z ∈ P.A) (hn : z ≠ 0) (hcost : z ∈ C.W w)
    (hp : 0 < P.p z) (hsmall : P.p z ≤ 4*d^3) (hslope : d^2*w ≤ 48*P.p z)
    (realize : ∀ m ≥ 4*d^3, ∃ x ∈ P.A, x ≠ 0 ∧ P.p x = m)
    (base : ∀ x ∈ P.A, P.p x ≤ 8*d^3 → x ∈ C.W c) :
    ∀ x ∈ P.A, P.p x ≤ 43*d^3 → x ∈ C.W (c + 1872*d) := by
  suffices aux : ∀ m, ∀ x ∈ P.A, P.p x = m → m ≤ 43*d^3 →
      x ∈ C.W (c + 1872*d) from fun x h => aux _ x h rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hx hm htop
    by_cases hs : m ≤ 8*d^3
    · exact C.mono (Nat.le_add_right _ _) (base x hx (hm.le.trans hs))
    have hx0 : x ≠ 0 := by
      intro h
      rw [h,P.zero] at hm
      omega
    obtain ⟨k,t,he,ht,ht'⟩ := split_order (m := m) (b := 4*d^3) (by omega) hp hsmall
    obtain ⟨a,ha,ha0,pa⟩ := realize t ht
    have hkc := digit_cost (k := k) hd hslope (by omega)
    have hw : a*z^k ∈ C.W (c+1872*d) :=
      C.mul (base _ ha (by omega)) (C.mono hkc (C.power hcost k))
    have hb := P.A.mul_mem ha (P.A.pow_mem hz k)
    have hb0 := mul_ne_zero ha0 (pow_ne_zero k hn)
    have pe : P.p x = P.p (a*z^k) := by
      rw [P.mul ha (P.A.pow_mem hz k) ha0 (pow_ne_zero _ hn),P.power hz hn,pa,hm]
      omega
    by_cases sub0 : x-a*z^k = 0
    · exact (sub_eq_zero.mp sub0).symm ▸ hw
    have lt := P.drop hx hb hx0 hb0 pe sub0
    have hh := ih (P.p (x-a*z^k)) (by omega) _ (P.A.sub_mem hx hb) rfl (by omega)
    simpa only [sub_add_cancel] using C.add hh hw

#print axioms Cost.power
#print axioms split_order
#print axioms digit_cost
#print axioms Place.fill
end
end Cubic206
