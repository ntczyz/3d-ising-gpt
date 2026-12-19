import Numerator228
import Mathlib.Topology.Algebra.Polynomial
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem zContinuous (P:Polynomial ℤ) : Continuous (fun x:ℝ=>fromZ x P) :=
  P.continuous_eval₂ (Int.castRingHom ℝ)

theorem dividesOne (P:Polynomial ℤ) (h:fromZ 1 P=0) : 1-X∣P := by
  have a := eval₂_at_apply (p:=P) (Int.castRingHom ℝ) 1
  rw [map_one] at a
  have b : (↑(P.eval 1):ℝ)=0 := Eq.trans a.symm h
  have e : (X-C (1:ℤ))∣P := dvd_iff_isRoot.mpr (show P.eval 1=0 by exact_mod_cast b)
  rw [map_one] at e
  rw [←neg_sub,neg_dvd]
  exact e

theorem dividesRate (B:ℝ→ℝ) (c:Continuous B) (n:ℕ) (P:Polynomial ℤ)
    (h:∀x∈Set.Ioo (0:ℝ) 1,|fromZ x P|≤(1-x)^n*B x) : (1-X)^n∣P := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have a : Continuous (fun x:ℝ=> (1-x)^(n+1)*B x) :=
      ((continuous_const.sub continuous_id).pow _).mul c
    have b : ∀ᶠ x in 𝓝[<] (1:ℝ),|fromZ x P|≤(1-x)^(n+1)*B x := by
      filter_upwards [Ioo_mem_nhdsWithin_Iio (show (1:ℝ)∈Set.Ioc 0 1 from
        ⟨zero_lt_one,le_refl _⟩)] with x hx
      exact h x hx
    have t := le_of_tendsto_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (zContinuous P).abs.continuousAt.tendsto)
      (tendsto_nhdsWithin_of_tendsto_nhds a.continuousAt.tendsto) b
    have j : |fromZ 1 P|≤(1-(1:ℝ))^(n+1)*B 1 := t
    simp only [sub_self,zero_pow (Nat.succ_ne_zero n),zero_mul] at j
    obtain ⟨Q,e⟩ := dividesOne P (abs_nonpos_iff.mp j)
    have q : (1-X)^n∣Q := by
      apply ih
      intro x hx
      have v := h x hx
      have k := sub_pos.mpr hx.2
      rw [e,map_mul,map_sub,map_one,fromZX,abs_mul,abs_of_pos k,pow_succ',mul_assoc] at v
      exact (mul_le_mul_left k).mp v
    rw [e,pow_succ']
    exact mul_dvd_mul_left _ q

#print axioms dividesOne
#print axioms dividesRate

end Audit228
end
