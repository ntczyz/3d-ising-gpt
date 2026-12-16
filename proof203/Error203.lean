import Shift203
import Translate203
import Kernel202

namespace Error203
open Shift203 Translate203 Real Kernel202
noncomputable section

theorem quadratic (m : ℕ) : (m:ℝ)^2 ≤ cost m := by
  induction m with
  | zero => simp [cost]
  | succ m ih =>
    rw [cost,Nat.cast_succ]
    have r : (m:ℝ)≤(m:ℝ)^2 := by
      rcases Nat.eq_zero_or_pos m with h|h
      · simp [h]
      have : 1≤(m:ℝ) := by exact_mod_cast h
      nlinarith
    nlinarith only [ih,r,sq_nonneg (m:ℝ)]

def penalty (C M : ℝ) : ℝ := 300*C/M
def defect (m C M : ℝ) : ℝ := 16*m^2*prob C M

theorem scale_error (C M A B P Q : ℝ) (hc : 1≤C) (hm : 1≤M)
    (a : -3/2*mass (M^3)≤A-P ∧ A-P≤mass (M^3))
    (b : -3/2*mass (M^3)≤B-Q ∧ B-Q≤mass (M^3)) :
    |(P-Q)/prob C M-(A-B)/prob C M|≤penalty C M := by
  have hp : 0<prob C M := by unfold prob;positivity
  have v := (mass_bound (M^3) (one_le_pow_of_one_le hm _)).2
  have s : |P-Q-(A-B)|≤5/2*(1/M^3) := by
    rw [abs_le]
    constructor <;> linarith only [a,b,v]
  rw [←sub_div,abs_div,abs_of_pos hp]
  apply le_trans (div_le_div_of_nonneg_right s hp.le)
  unfold prob penalty
  apply le_of_eq
  field_simp
  ring

theorem error {T q P Q U R E : ℝ} (pp : 0<Q) (pq : Q≤1)
    (ord : log Q≤T) (up : 0<P+R) (top : T≤log (P+R))
    (delta : P-Q≤U) (diff : |q-T|≤E) :
    exp (q-E)≤P+R ∧ P-exp (q-E)≤U+2*E := by
  obtain ⟨d,e⟩ := abs_le.mp diff
  constructor
  · exact (le_log_iff_exp_le up).mp (by linarith)
  · have l : Q*exp (-2*E)≤exp (q-E) := by
      rw [←exp_log pp,←exp_add]
      exact exp_le_exp.mpr (by linarith only [d,ord])
    have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-2*E)) pp.le
    have b := mul_le_mul_of_nonneg_right pq (show 0≤E by linarith only [d,e])
    linarith only [delta,l,a,b]

theorem nuisance (m C M : ℝ) (hc : 1≤C) (hm : 1≤M) (bound : m^2≤C) :
    defect m C M ≤ 1/M^2 := by
  unfold defect prob
  rw [←mul_div_assoc,div_le_div_iff (by positivity) (by positivity)]
  have p : 0≤C*M^2 := by positivity
  linarith only [p,mul_le_mul_of_nonneg_right bound (sq_nonneg M)]

theorem local_probability (K M C m B T q P Q : ℝ) (hk : 0≤K) (hm : 1≤M)
    (hc : 1≤C) (bm : m^2≤C) (hb : 0≤B)
    (pp : 0<Q) (pq : Q≤1) (ord : log Q≤T)
    (up : 0<P+defect m C M) (top : T≤log (P+defect m C M))
    (modulus : P-Q≤B*9100*sqrt (shift K M))
    (diff : |q-T|≤penalty C M) :
    |exp (q-penalty C M)-P|≤(2275*B+600*C)/M := by
  have v := mul_le_mul_of_nonneg_left (step_shift K M hk hm).2.2.2
    (show 0≤B*9100 by positivity)
  have a : P-Q≤2275*B/M := by
    apply (modulus.trans v).trans
    apply le_of_eq
    ring
  obtain ⟨r,s⟩ := error pp pq ord up top a diff
  have t := nuisance m C M hc hm bm
  have u : 1/M^2≤(2275*B+600*C)/M :=
    (one_div_le_one_div_of_le (by positivity : 0<M) (by nlinarith only [hm] : M≤M^2)).trans
      (div_le_div_of_nonneg_right (by linarith only [hb,hc] : (1:ℝ)≤2275*B+600*C) (by positivity))
  rw [abs_le]
  constructor
  · unfold penalty at *
    simp only [div_eq_mul_inv] at s ⊢
    linarith only [s]
  · linarith only [r,t,u]

#print axioms quadratic
#print axioms scale_error
#print axioms error
#print axioms nuisance
#print axioms local_probability
end
end Error203
