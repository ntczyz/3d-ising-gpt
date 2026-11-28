import CycleDerivative132
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace CycleEnergyBound132
open CycleTrace132 CycleLog132
open Filter
noncomputable section

theorem smooth (w : ℝ) (hw : 0<w) (w1 : w<1) :
    DifferentiableAt ℝ r w ∧ DifferentiableAt ℝ h w ∧ 0<r w := by
  obtain ⟨big,low,_⟩ := full_rank w hw w1
  have up : 0<plus w := lt_of_lt_of_le zero_lt_one big
  have disc0 : disc w≠0 := (show 0<disc w by unfold disc; positivity).ne'
  have below : z w-minus w≠0 := (sub_pos.mpr (mixing w hw.le w1.le).1).ne'
  have diffA : DifferentiableAt ℝ a w := by unfold a; fun_prop
  have diffD : DifferentiableAt ℝ disc w := by unfold disc; fun_prop
  have left : DifferentiableAt ℝ plus w := (diffA.add (diffD.sqrt disc0)).div_const _
  have right : DifferentiableAt ℝ minus w := (diffA.sub (diffD.sqrt disc0)).div_const _
  have dz : DifferentiableAt ℝ z w := by unfold z; fun_prop
  exact ⟨right.div left up.ne',(left.sub dz).div (dz.sub right) below,div_pos low up⟩

def component (u : ℝ → ℝ) (n : Nat) (w : ℝ) := Real.log (1+u w*(r w)^n)
def A (w : ℝ) := 1+|deriv h w|+|deriv r w|/r w

theorem local_bound (w : ℝ) (hw : 0<w) (w1 : w<1) (u : ℝ → ℝ)
    (du : DifferentiableAt ℝ u w) (nn : 0≤u w) (hu : u w≤1) (dmax : |deriv u w|≤|deriv h w|) (n : Nat) :
    DifferentiableAt ℝ (component u n) w ∧
    |deriv (component u n) w|≤A w*((n:ℝ)+1)*(4/27:ℝ)^n := by
  obtain ⟨dr,_,pr⟩ := smooth w hw w1
  have cap := (root_bounds w hw.le w1.le).2.2.2.2
  have hpow : r w*(n:ℝ)*(r w)^(n-1)=(n:ℝ)*(r w)^n := by
    cases n <;> simp [pow_succ]
    ring
  have exactD : HasDerivAt (component u n)
      (((deriv u w+u w*(n:ℝ)*(deriv r w/r w))*(r w)^n)/(1+u w*(r w)^n)) w := by
    have hc := ((du.hasDerivAt.mul (dr.hasDerivAt.pow n)).const_add 1).log
      (by positivity : 0<1+u w*(r w)^n).ne'
    convert hc using 1
    apply congrArg (fun x => x/(1+u w*(r w)^n))
    field_simp
    linear_combination -u w*deriv r w*hpow
  have v := abs_nonneg (deriv h w)
  have d := div_nonneg (abs_nonneg (deriv r w)) pr.le
  have zpow := pow_nonneg pr.le n
  have np : 0≤(n:ℝ) := Nat.cast_nonneg _
  have uD : |u w| * (n:ℝ)≤1*(n:ℝ) := mul_le_mul_of_nonneg_right ((abs_of_nonneg nn).symm ▸ hu) np
  have componentBound : |deriv u w+u w*(n:ℝ)*(deriv r w/r w)|≤A w*((n:ℝ)+1) := by
    have tri := abs_add (deriv u w) (u w*(n:ℝ)*(deriv r w/r w))
    simp only [abs_mul,abs_div,abs_of_nonneg np,abs_of_pos pr] at tri
    have part := mul_le_mul_of_nonneg_right uD d
    unfold A; nlinarith only [tri,part,dmax,d,np,v,mul_nonneg np v]
  have dn : 1≤1+u w*(r w)^n := by linarith only [mul_nonneg nn zpow]
  have scale : 0≤A w*((n:ℝ)+1) := componentBound.trans' (abs_nonneg _)
  refine ⟨exactD.differentiableAt,?_⟩
  rw [exactD.deriv,abs_div,abs_mul,abs_of_nonneg zpow,abs_of_pos (lt_of_lt_of_le zero_lt_one dn)]
  calc
    _ ≤ |deriv u w+u w*(n:ℝ)*(deriv r w/r w)| * (r w)^n :=
      (div_le_iff (lt_of_lt_of_le zero_lt_one dn)).mpr (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) zpow) dn)
    _ ≤ _ := mul_le_mul componentBound (pow_le_pow_left pr.le cap _) zpow scale

def energyTerm (w : ℝ) (N : Nat) := ((RingCount132.rings N).card:ℝ)*CycleDerivative132.value w N

theorem bound (w : ℝ) (hw : 0<w) (w1 : w<1) (j : Nat) :
    |energyTerm w (j+2)|≤36*A w*((j:ℝ)+3)^2*(8/9:ℝ)^j := by
  obtain ⟨_,dh,rp⟩ := smooth w hw w1
  obtain ⟨_,_,hn,hu⟩ := mixing w hw.le w1.le
  have b0 (k : Nat) := local_bound w hw w1 (fun _=>1) (differentiableAt_const 1) (by norm_num) (by norm_num) (by simp) k
  have bh (k : Nat) := local_bound w hw w1 h dh hn hu le_rfl k
  have formula : (fun x => logWeight x (j+2)) =ᶠ[nhds w]
      (fun x => component (fun _=>1) (j+2) x+((j+2:Nat):ℝ)*(component h j x-component h (j+1) x)) := by
    filter_upwards [lt_mem_nhds hw,gt_mem_nhds w1] with x hx h1
    simpa only [component,one_mul] using exact_log x hx.le h1.le j
  have D := (b0 (j+2)).1.hasDerivAt.add (((bh j).1.hasDerivAt.sub (bh (j+1)).1.hasDerivAt).const_mul ((j+2:Nat):ℝ))
  have ed := (D.congr_of_eventuallyEq formula).deriv
  have ap : 0≤A w := by unfold A; positivity
  have relax (u : ℝ→ℝ) (k : Nat) (ord : j≤k) (cap : |deriv (component u k) w|≤A w*((k:ℝ)+1)*(4/27:ℝ)^k) :
      |deriv (component u k) w|≤A w*((k:ℝ)+1)*(4/27:ℝ)^j :=
    cap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ord) (by positivity))
  have one := relax _ _ (by omega) (b0 (j+2)).2
  have two := (bh j).2
  have three := relax _ _ (by omega) (bh (j+1)).2
  have dsub := abs_sub (deriv (component h j) w) (deriv (component h (j+1)) w)
  have per : |deriv (fun x=>logWeight x (j+2)) w| ≤ 3*A w*((j:ℝ)+3)^2*(4/27:ℝ)^j := by
    rw [ed]; apply (abs_add _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (j+2) : (0:ℝ)≤(j+2:Nat))]
    apply (add_le_add one (mul_le_mul_of_nonneg_left (dsub.trans (add_le_add two three)) (Nat.cast_nonneg _))).trans
    push_cast
    have pos : 0≤A w*(4/27:ℝ)^j := by positivity
    nlinarith only [pos, mul_nonneg (Nat.cast_nonneg j) pos, mul_nonneg (sq_nonneg (j:ℝ)) pos]
  have size : ((RingCount132.rings (j+2)).card:ℝ)≤(6:ℝ)^(j+1) := by exact_mod_cast RingCount132.count (j+2)
  rw [energyTerm,←CycleDerivative132.thermal w hw.le w1.le,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity : 0≤2*w)]
  have pref : ((RingCount132.rings (j+2)).card:ℝ)*(2*w)≤(6:ℝ)^(j+1)*2 :=
    mul_le_mul size (by linarith only [w1]) (by positivity) (by positivity)
  rw [←mul_assoc]
  calc
    _ ≤ ((6:ℝ)^(j+1)*2)*(3*A w*((j:ℝ)+3)^2*(4/27:ℝ)^j) := mul_le_mul pref per (abs_nonneg _) (by positivity)
    _ = _ := by rw [show (8/9:ℝ)=6*(4/27) by norm_num,mul_pow,pow_succ]; ring

theorem absolutely (w : ℝ) (hw : 0<w) (w1 : w<1) : Summable (fun j : Nat => |energyTerm w (j+2)|) := by
  have s (k : Nat) := summable_pow_mul_geometric_of_norm_lt_one k (r:=(8/9:ℝ)) (by norm_num [Real.norm_eq_abs])
  have env : Summable (fun j : Nat => 36*A w*((j:ℝ)+3)^2*(8/9:ℝ)^j) := by
    convert (((s 2).add ((s 1).mul_left 6)).add ((s 0).mul_left 9)).mul_left (36*A w) using 1
    funext j; dsimp; ring
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (bound w hw w1) env

end
end CycleEnergyBound132
