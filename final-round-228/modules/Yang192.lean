import Circle192

/-! Spin reversal and the Lee--Yang circle property of every finite graph. -/
namespace Yang192
open Circle192 Asano192 Finset
open scoped BigOperators
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
variable (a b : E → V) (q : E → ℝ) (F : Finset E)

def poly (z : ℂ) := Z a b q F (fun _ => z)

theorem flip (S : Finset V) : wt a b q F Sᶜ=wt a b q F S := by
  unfold wt
  apply prod_congr rfl
  intro i _
  simp only [wire,mem_compl,not_iff_not]

theorem spin (S : Finset V) (z : ℂ) (h : z≠0) :
    site Sᶜ (fun _ => z)=z^(Fintype.card V)*site S (fun _ => z⁻¹) := by
  simp only [site,prod_const,inv_pow]
  apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero S.card h)).mpr
  rw [←pow_add,card_compl]
  rw [Nat.sub_add_cancel (card_le_univ S)]

theorem reverse (z : ℂ) (h : z≠0) :
    poly a b q F z=z^(Fintype.card V)*poly a b q F z⁻¹ := by
  let p : (Finset V) ≃ (Finset V) := ⟨fun S => Sᶜ,fun S => Sᶜ,
    fun _ => compl_compl _,fun _ => compl_compl _⟩
  unfold poly Z
  conv_lhs => rw [←Equiv.sum_comp p]
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  change wt _ _ _ _ Sᶜ * site Sᶜ _ = _
  rw [flip,spin _ _ h]
  ring

theorem unit (simple : ∀ i∈F,a i≠b i)
    (p : ∀ i∈F,0≤q i) (k : ∀ i∈F,q i≤1)
    (z : ℂ) (hz : poly a b q F z=0) : Complex.normSq z=1 := by
  have small : ∀ u : ℂ, inside u → poly a b q F u≠0 :=
    fun u hu => ferromagnetic a b q F simple p k _ (fun _ => hu)
  rcases lt_trichotomy (Complex.normSq z) 1 with h|h|h
  · exact (small z h hz).elim
  · exact h
  · have nz := Complex.normSq_pos.mp (lt_trans zero_lt_one h)
    have inv : inside z⁻¹ := by
      rw [inside,Complex.normSq_inv]
      rw [←one_div,div_lt_iff (lt_trans zero_lt_one h),one_mul]
      exact h
    rw [reverse a b q F z nz] at hz
    exact (mul_ne_zero (pow_ne_zero _ nz) (small _ inv) hz).elim

#print axioms flip
#print axioms spin
#print axioms reverse
#print axioms unit
end
end Yang192
