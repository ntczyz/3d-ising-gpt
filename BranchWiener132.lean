import BranchAlgebra132
import EvalWall130

namespace BranchWiener132
open PowerSeries RodBranch131 BranchPort132 BranchAlgebra132
open JetDisk130 (N c radius)
open scoped BigOperators
noncomputable section

def Bound (f : S) (b : ℝ) := ∀ n,N n radius f≤b
def Good (f : S) := ∃ b,Bound f b
theorem weaken {f : S} {a b : ℝ} (h : Bound f a) (le : a≤b) : Bound f b := fun n => (h n).trans le
theorem bzero : Bound 0 0 := fun n => (JetDisk130.zero n radius).le
theorem bone : Bound 1 1 := fun n => (JetDisk130.one n radius).le
theorem bx (n : ℕ) : Bound (X^n) (radius^n) := fun _ => JetDisk130.variable_power _ n _ (by norm_num)
theorem badd {f g : S} {a b : ℝ} (hf : Bound f a) (hg : Bound g b) : Bound (f+g) (a+b) :=
  fun n => (JetDisk130.add_bound n _ (by norm_num) _ _).trans (add_le_add (hf n) (hg n))
theorem bneg {f : S} {a : ℝ} (hf : Bound f a) : Bound (-f) a :=
  fun n => (JetDisk130.neg n _ _).le.trans (hf n)
theorem bsub {f g : S} {a b : ℝ} (hf : Bound f a) (hg : Bound g b) : Bound (f-g) (a+b) := by
  rw [sub_eq_add_neg]; exact badd hf (bneg hg)
theorem bmul {f g : S} {a b : ℝ} (hf : Bound f a) (hg : Bound g b) : Bound (f*g) (a*b) :=
  fun n => (JetDisk130.mul_bound n _ (by norm_num) _ _).trans
    (mul_le_mul (hf n) (hg n) (JetDisk130.nonneg _ _ (by norm_num) _) ((JetDisk130.nonneg _ _ (by norm_num) _).trans (hf n)))
theorem bpow {f : S} {a : ℝ} (hf : Bound f a) (n : ℕ) : Bound (f^n) (a^n) := by
  induction n with
  | zero => simpa using bone
  | succ n ih => simpa only [pow_succ] using bmul ih hf

theorem invBound {f : S} (unit : constantCoeff ℝ f=1) (small : Bound (1-f) (1/2)) : Bound f⁻¹ 2 := by
  intro n
  have idn : f⁻¹=1+(1-f)*f⁻¹ := by rw [sub_mul,one_mul,mul_comm f _,inv_unit unit]; ring
  have h := JetDisk130.add_bound n radius (by norm_num) 1 ((1-f)*f⁻¹)
  rw [←idn,JetDisk130.one] at h
  have m := (JetDisk130.mul_bound n radius (by norm_num) (1-f) f⁻¹).trans
    (mul_le_mul_of_nonneg_right (small n) (JetDisk130.nonneg n _ (by norm_num) f⁻¹))
  linarith

def picard : ℕ → S
  | 0 => 0
  | n+1 => X^2+X^4*picard n*(1-picard n)
theorem iterate_bound (n : ℕ) : Bound (picard n) (1/4) := by
  induction n with
  | zero => exact weaken bzero (by norm_num)
  | succ n ih => exact weaken (badd (bx 2) (bmul (bmul (bx 4) ih) (bsub bone ih))) (by norm_num [radius])

theorem iterate_agrees (n : ℕ) : (X:S)^n∣limitPort-picard n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    have s := port_root
    unfold eqn at s
    calc
      _ ∣ X^(n+1)*(X^3*v*(1-limitPort-picard n)) := dvd_mul_right _ _
      _ = limitPort-picard (n+1) := by
        rw [picard,pow_succ X n]
        linear_combination -s-(X:S)^4*(1-limitPort-picard n)*hv

theorem port_bound : Bound limitPort (1/4) := by
  intro n
  have same : N n radius limitPort=N n radius (picard (n+1)) := by
    unfold N WallNorm130.size
    apply Finset.sum_congr rfl
    intro i hi
    have eqn := X_pow_dvd_iff.mp (iterate_agrees (n+1)) i (Finset.mem_range.mp hi)
    rw [map_sub,sub_eq_zero] at eqn
    simp only [c,eqn]
  rw [same]
  exact iterate_bound (n+1) n

theorem budget {f : S} {b : ℝ} (h : Bound f b) : LimitWall130.Budget (c f) radius b := by
  intro n
  cases n with
  | zero => simpa using (JetDisk130.nonneg 0 radius (by norm_num) f).trans (h 0)
  | succ n => simpa only [Real.norm_eq_abs] using h n

theorem absolute {f : S} (good : Good f) {w : ℝ} (small : |w|≤radius) :
    Summable (fun k : ℕ => ‖c f k*w^k‖) :=
  LimitWall130.absolute (by norm_num : 0<radius) (budget good.choose_spec) w small

def val (w : ℝ) (f : S) := ∑' k : ℕ,c f k*w^k

theorem norm_bound {f : S} {b w : ℝ} (h : Bound f b) (small : |w|≤radius) : |val w f|≤b := by
  have e := LimitWall130.remainder (by norm_num : 0<radius) (budget h) w small 0
  simpa [val,Real.norm_eq_abs] using e

theorem sum_add {w : ℝ} (hw : |w|≤radius) {f g : S} (bf : Good f) (bg : Good g) :
    val w (f+g)=val w f+val w g := by
  simpa only [val,c,map_add,add_mul] using ((absolute bf hw).of_norm.hasSum.add (absolute bg hw).of_norm.hasSum).tsum_eq
theorem sum_sub {w : ℝ} (hw : |w|≤radius) {f g : S} (bf : Good f) (bg : Good g) :
    val w (f-g)=val w f-val w g := by
  simpa only [val,c,map_sub,sub_mul] using ((absolute bf hw).of_norm.hasSum.sub (absolute bg hw).of_norm.hasSum).tsum_eq
theorem sum_mul {w : ℝ} (hw : |w|≤radius) {f g : S} (bf : Good f) (bg : Good g) :
    val w (f*g)=val w f*val w g :=
  (EvalWall130.cauchy (c f) (c g) (c (f*g)) w (absolute bf hw) (absolute bg hw)
    (fun k => PowerSeries.coeff_mul k f g)).symm
theorem sum_Xpow (w : ℝ) (n : ℕ) : val w (X^n)=w^n := by
  unfold val
  simp only [c,coeff_X_pow,ite_mul,one_mul,zero_mul]
  rw [tsum_eq_single n]
  · simp
  · intro k ne
    exact if_neg ne
theorem sum_one (w : ℝ) : val w 1=1 := by simpa using sum_Xpow w 0
theorem sum_zero (w : ℝ) : val w 0=0 := by simp [val,c]
theorem sum_inv {w : ℝ} (hw : |w|≤radius) {f : S} (bf : Good f) (bi : Good f⁻¹)
    (h : constantCoeff ℝ f=1) : val w f⁻¹=(val w f)⁻¹ := by
  have e := sum_mul hw bi bf
  rw [inv_unit h,sum_one] at e
  exact eq_inv_of_mul_eq_one_left e.symm

end
end BranchWiener132
