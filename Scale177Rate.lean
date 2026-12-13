import Scale177No
import Scale177Unique
namespace Scale177
open Real Filter InverseLimit148
open scoped Topology BigOperators
noncomputable section

/-- Only the two cubic inequalities are needed. They do not require identifying
the exact cubic rate with the pressure. -/
def rates (F : Data) (x : ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ m ≥ N,
    -4*log (U x)*(m:ℝ)^3-C*(m:ℝ)^2 ≤ 3*log (F.b (2*m)) ∧
    3*log (F.b (2*m)) ≤ -4*log (L x)*(m:ℝ)^3+C*(m:ℝ)^2

theorem compare_rates (F T : Data) (x y : ℝ)
    (ux : 0 < U x) (ly : 0 < L y)
    (fx : rates F x) (ty : rates T y)
    (tp : ∀ n, 0 < T.b n) (d : ℕ) (hd : 2 ≤ d)
    {A : ℝ} (ha : 0<A) (eq : ∀ j,F.b (d*j)=A*T.b j) :
    L y ≤ (U x)^(d^3) := by
  obtain ⟨C,N,hc⟩ := fx
  obtain ⟨D,M,hD⟩ := ty
  apply (Real.log_le_log_iff ly (pow_pos ux _)).mp
  rw [Real.log_pow,Nat.cast_pow]
  by_contra! h
  let δ := 4*(log (L y)-(d:ℝ)^3*log (U x))
  have pos : 0 < δ := by dsimp only [δ];linarith
  let R := C*(d:ℝ)^2+D+3*|log A|
  obtain ⟨k,hk⟩ := exists_nat_gt (R/δ)
  let m := k+N+M+1
  have hl : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hp : 0 < (m:ℝ) := by linarith
  have main : R < (m:ℝ)*δ := (div_lt_iff pos).mp
    (hk.trans_le (Nat.cast_le.mpr (show k ≤ m by omega)))
  have ld : m ≤ d*m := by
    have g := Nat.mul_le_mul_right m (show 1≤d by omega)
    simpa using g
  have f := (hc (d*m) (by omega)).1
  rw [show 2*(d*m) = d*(2*m) by ring,eq,log_mul ha.ne' (tp _).ne',Nat.cast_mul] at f
  have g := (hD m (by omega)).2
  have b := (le_abs_self (log A)).trans (le_mul_of_one_le_right
    (abs_nonneg _) (one_le_pow_of_one_le hl 2))
  have w := mul_lt_mul_of_pos_right main (pow_pos hp 2)
  dsimp only [δ,R] at w
  linarith only [f,g,b,w]

theorem tangent {x t : ℝ} (p : 0 ≤ x) (b : 0 ≤ t) (d : ℕ) :
    t^(d+1) + ((d:ℝ)+1)*t^d*(x-t) ≤ x^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ]
    have z := mul_nonneg (mul_nonneg (show 0 ≤ (d:ℝ)+1 by positivity)
      (pow_nonneg b d)) (sq_nonneg (x-t))
    rw [pow_succ x (d+1)]
    have e := mul_le_mul_of_nonneg_right ih p
    simp only [pow_succ t] at z e ⊢
    linarith only [z,e]

theorem jensen (F : Data) (t : ℝ) (p : 0≤t) (e : F.c 1=t*F.c 0) (d : ℕ) (hd : 2 ≤ d) :
    t^d*F.c 0 ≤ F.c d := by
  cases d with
  | zero => omega
  | succ d =>
    have a := (F.hc 0).const_mul (t^(d+1))
    have b := ((F.hc 1).sub ((F.hc 0).const_mul t)).const_mul (((d:ℝ)+1)*t^d)
    have c := a.add b
    rw [e,sub_self,mul_zero,add_zero] at c
    apply le_of_tendsto_of_tendsto' c (F.hc _)
    intro l
    simp only [moment,avg, Finset.mul_sum, ←Finset.sum_sub_distrib,←Finset.sum_add_distrib,
      pow_one,pow_zero,mul_one]
    apply Finset.sum_le_sum
    intro i h
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (tangent ((F.spec l).pos _ h).le p d) ((F.spec l).nonneg _ h))

#print axioms compare_rates
#print axioms jensen
end
end Scale177
