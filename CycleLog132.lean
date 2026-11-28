import CyclePolynomial132
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CycleLog132
open CycleTrace132
open WalkConvergence131 (q)
noncomputable section

def z (w : ℝ) := 1+w^6
def r (w : ℝ) := minus w/plus w
def c (w : ℝ) := (z w-minus w)/(plus w-minus w)
def h (w : ℝ) := (plus w-z w)/(z w-minus w)

theorem root_bounds (w : ℝ) (hw : 0≤w) (w1 : w≤1) :
    1≤plus w ∧ 0≤minus w ∧ minus w<plus w ∧ 0≤r w ∧ r w≤4/27 := by
  rcases hw.eq_or_lt with e|lo
  · subst w; norm_num [plus,minus,a,disc,r]
  rcases w1.eq_or_lt with e|up
  · subst w
    have sq : Real.sqrt 4=2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num [plus,minus,a,disc,r,sq]
  obtain ⟨large,pos,sep⟩ := full_rank w lo up
  have cap := (correction w lo up 1).2.2
  exact ⟨large,pos.le,sep,div_nonneg pos.le (by linarith),by simpa [r] using cap⟩

theorem mixing (w : ℝ) (hw : 0≤w) (w1 : w≤1) : minus w<z w ∧ 0<c w ∧ 0≤h w ∧ h w≤1 := by
  obtain ⟨_,_,sep,_,_⟩ := root_bounds w hw w1
  obtain ⟨s,p⟩ := roots w
  have mid : plus w+minus w≤2*z w := by rw [s]; unfold a z; nlinarith only [pow_le_one 4 hw w1,pow_nonneg hw 6]
  have lo : minus w<z w := by linarith only [mid,sep]
  have polynomial : (z w-minus w)*(z w-plus w) = -(w^10*(1-w^2)) := by
    calc
      _ = (z w)^2-z w*(plus w+minus w)+plus w*minus w := by ring
      _ = _ := by rw [s,p]; unfold z a b; ring
  have non : 0≤w^10*(1-w^2) := mul_nonneg (pow_nonneg hw _) (sub_nonneg.mpr (pow_le_one _ hw w1))
  have hi : z w≤plus w := by by_contra! bad; have := mul_pos (sub_pos.mpr lo) (sub_pos.mpr bad); linarith only [this,polynomial,non]
  exact ⟨lo,div_pos (sub_pos.mpr lo) (sub_pos.mpr sep),div_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo.le),
    (div_le_iff (sub_pos.mpr lo)).mpr (by linarith only [mid])⟩

theorem rods (w : ℝ) (hw : 0≤w) (w1 : w≤1) (n : Nat) :
    q w n=c w*(plus w)^n*(1+h w*(r w)^n) := by
  obtain ⟨_,_,sep,_,_⟩ := root_bounds w hw w1
  obtain ⟨between,_,_,_⟩ := mixing w hw w1
  have d := (sub_pos.mpr sep).ne'
  have f := (sub_pos.mpr between).ne'
  have pair (j : Nat) : c w*(plus w)^j*(1+h w*(r w)^j)=c w*(plus w)^j+c w*h w*(minus w)^j := by
    unfold r; rw [div_pow]; field_simp; ring
  rw [pair]
  obtain ⟨rootA,rootB⟩ := roots w
  have same : WalkConvergence131.b w=CycleTrace132.b w := by unfold CycleTrace132.b WalkConvergence131.b; ring
  refine Nat.twoStepInduction (P:=fun j => q w j=c w*(plus w)^j+c w*h w*(minus w)^j) ?_ ?_ (fun j ih jh => ?_) n
  · change q w 0=_
    rw [(WalkConvergence131.initial w).1]; simp only [pow_zero,mul_one]; unfold c h; field_simp; ring
  · change q w 1=_
    rw [(WalkConvergence131.initial w).2]; change z w=_
    simp only [pow_one]; unfold c h; field_simp; ring
  · change q w (j+2)=_
    rw [WalkConvergence131.recurrence,jh,ih,same,←rootB,show 1+w^4=a w by rfl,←rootA]
    simp only [pow_succ]; ring

def logWeight (w : ℝ) (N : Nat) :=
  Real.log (Z w N)-(N:ℝ)*(Real.log (q w (N-1))-Real.log (q w (N-2)))

theorem exact_log (w : ℝ) (hw : 0≤w) (w1 : w≤1) (j : Nat) :
    logWeight w (j+2)=Real.log (1+(r w)^(j+2))+((j+2:Nat):ℝ)*
      (Real.log (1+h w*(r w)^j)-Real.log (1+h w*(r w)^(j+1))) := by
  obtain ⟨big,_,_,rn,_⟩ := root_bounds w hw w1
  obtain ⟨_,cp,hn,_⟩ := mixing w hw w1
  have high : 0<plus w := lt_of_lt_of_le zero_lt_one big
  have factor (m : Nat) : Z w m=(plus w)^m*(1+(r w)^m) := by
    rw [exact_trace]; unfold r; rw [div_pow]; field_simp
  have each (m : Nat) : Real.log (q w m)=Real.log (c w)+(m:ℝ)*Real.log (plus w)+Real.log (1+h w*(r w)^m) := by
    rw [rods w hw w1,Real.log_mul (mul_pos cp (pow_pos high _)).ne' (by positivity : 0<1+h w*(r w)^m).ne',
      Real.log_mul cp.ne' (pow_pos high _).ne',Real.log_pow]
  unfold logWeight
  rw [show j+2-1=j+1 by omega,show j+2-2=j by omega,factor,each,each,
    Real.log_mul (pow_pos high _).ne' (by positivity : 0<1+(r w)^(j+2)).ne',Real.log_pow]
  push_cast; ring

theorem bound (w : ℝ) (hw : 0≤w) (w1 : w≤1) (j : Nat) :
    0≤logWeight w (j+2) ∧ logWeight w (j+2)≤(4/27:ℝ)^(j+2)+((j+2:Nat):ℝ)*(4/27:ℝ)^j := by
  obtain ⟨_,_,_,rn,cap⟩ := root_bounds w hw w1
  obtain ⟨_,_,hn,hu⟩ := mixing w hw w1
  have r1 : r w≤1 := by linarith
  have order := pow_le_pow_of_le_one rn r1 (by omega : j≤j+1)
  have diff := Real.log_le_log (by positivity : 0<1+h w*(r w)^(j+1)) (add_le_add_left (mul_le_mul_of_nonneg_left order hn) 1)
  have minlog (y : ℝ) (nn : 0≤y) : 0≤Real.log (1+y) := Real.log_nonneg (by linarith)
  have maxlog (y : ℝ) (nn : 0≤y) : Real.log (1+y)≤y := by linarith only [Real.log_le_sub_one_of_pos (by linarith : 0<1+y)]
  rw [exact_log w hw w1]
  constructor
  · exact add_nonneg (minlog _ (pow_nonneg rn _)) (mul_nonneg (by positivity) (sub_nonneg.mpr diff))
  · apply add_le_add ((maxlog _ (pow_nonneg rn _)).trans (pow_le_pow_left rn cap _))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have up := maxlog _ (mul_nonneg hn (pow_nonneg rn j))
    have down := minlog _ (mul_nonneg hn (pow_nonneg rn (j+1)))
    have gain := mul_le_mul_of_nonneg_right hu (pow_nonneg rn j)
    linarith only [up,down,gain,pow_le_pow_left rn cap j]

end
end CycleLog132
