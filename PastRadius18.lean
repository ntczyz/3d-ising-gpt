import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace PastRadius18
abbrev P := ℤ × ℤ × ℤ
def shift (v a : P) : P := (v.1-a.1,v.2.1-a.2.1,v.2.2-a.2.2)
def cube (r : ℤ) (v : P) : Prop :=
  0 ≤ v.1 ∧ v.1 ≤ r ∧ 0 ≤ v.2.1 ∧ v.2.1 ≤ r ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ r
def prism (r : ℤ) (v : P) : Prop :=
  -r ≤ v.1 ∧ v.1 ≤ r ∧ -r ≤ v.2.1 ∧ v.2.1 ≤ r ∧ -r ≤ v.2.2 ∧ v.2.2 ≤ 0
def early (v a : P) (j i : ℕ) : Prop := v.2.2 < a.2.2 ∨
  (v.2.2=a.2.2 ∧ (v.2.1<a.2.1 ∨ (v.2.1=a.2.1 ∧ (v.1<a.1 ∨ (v.1=a.1 ∧ j<i)))))
theorem order_shift (v a : P) (j i : ℕ) :
    early v a j i ↔ early (shift v a) (0,0,0) j i := by
  unfold early shift
  simp only
  omega
theorem vertex_embed (r : ℤ) (v a : P) (hv : cube r v) (ha : cube r a)
    (h : v.2.2 ≤ a.2.2) : prism r (shift v a) := by
  unfold cube at hv ha
  unfold prism shift
  simp only
  omega
theorem gap (n u v uR vR finite cap : ℝ) (hn : 0<n)
    (box : n*finite ≤ (n-1)*(uR+vR)) (tile : n*(u+v-finite) ≤ 3*cap) :
    (u-uR)+(v-vR) ≤ (3*cap-(uR+vR))/n := by
  apply (le_div_iff hn).2
  nlinarith
theorem one_gap (a b bound : ℝ) (ha : 0≤a) (hb : 0≤b) (h : a+b≤bound) :
    a≤bound ∧ b≤bound := by constructor <;> linarith
theorem log_lower (t c d : ℝ) (ht : 0≤t) (hc : 0≤c) (hd : c≤d) (h1 : d≤1) :
    t*(d-c)/(1+t) ≤ Real.log (1+t*d)-Real.log (1+t*c) := by
  have hp : 0<1+t*c := by linarith [mul_nonneg ht hc]
  have hq : 0<1+t*d := by linarith [mul_nonneg ht (hc.trans hd)]

  have hh := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at hh
  have hratio : (1+t*c)/(1+t*d)-1 = -(t*(d-c)/(1+t*d)) := by
    field_simp [hq.ne']; ring
  rw [hratio] at hh
  have hcmp : t*(d-c)/(1+t) ≤ t*(d-c)/(1+t*d) := by
    apply div_le_div_of_nonneg_left (mul_nonneg ht (sub_nonneg.mpr hd)) hq
    linarith [mul_le_mul_of_nonneg_left h1 ht]
  linarith
theorem two_local_fields (a b s : ℝ) (ha : |a| ≤ s) (hb : |b| ≤ s) :
    a*b ≤ s^2 := by
  calc
    _ ≤ |a*b| := le_abs_self _
    _ = |a| * |b| := abs_mul _ _
    _ ≤ s*s := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)
    _ = s^2 := by ring
end PastRadius18
