import WalkRealRod131
import Mathlib.Analysis.SpecificLimits.Normed

namespace WalkConvergence131
noncomputable section
open scoped BigOperators

def term (w : ℝ) (n : Nat) := (3:ℝ)^(n+1)*Real.log (f w n)

theorem f_bounds (w : ℝ) (n : Nat) (hw : 0≤w) (w1 : w≤1) :
    1≤f w n ∧ f w n-1≤w^6*(4/27:ℝ)^(n+1) := by
  have u:=b_bounds w hw w1
  have z:=q_one_le w (n+1) hw
  have den : 1≤(q w (n+1))^2 := by nlinarith only [z,sq_nonneg (q w (n+1)-1)]
  have pos : 0<(q w (n+1))^2 := lt_of_lt_of_le zero_lt_one den
  have num : 0≤w^6*(b w)^(n+1) := mul_nonneg (pow_nonneg hw _) (pow_nonneg u.1 _)
  have inc := increment w n hw
  constructor
  · have ok := div_nonneg num pos.le; linarith only [ok,inc]
  · rw [inc]
    calc
      _ ≤ w^6*(b w)^(n+1) := (div_le_iff pos).mpr (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left den num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left u.1 u.2 _) (pow_nonneg hw _)

theorem term_bounds (w : ℝ) (n : Nat) (hw : 0≤w) (w1 : w≤1) :
    0≤term w n ∧ term w n≤w^6*(4/9:ℝ)^(n+1) := by
  obtain ⟨pos,cap⟩ := f_bounds w n hw w1
  have logcap := (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one pos)).trans cap
  refine ⟨mul_nonneg (by positivity) (Real.log_nonneg pos),?_⟩
  calc
    term w n ≤ (3:ℝ)^(n+1)*(w^6*(4/27:ℝ)^(n+1)) :=
      mul_le_mul_of_nonneg_left logcap (by positivity)
    _ = _ := by rw [show (4/9:ℝ)=3*(4/27) by norm_num,mul_pow]; ring

-- m starts at zero, so j=N+m+1 runs over exactly the omitted lengths j>N.
theorem tail (w : ℝ) (N : Nat) (hw : 0≤w) (w1 : w≤1) :
    Summable (fun m => term w (N+m)) ∧
    0≤∑' m,term w (N+m) ∧
    (∑' m,term w (N+m))≤(9/5:ℝ)*w^6*(4/9:ℝ)^(N+1) := by
  let a := w^6*(4/9:ℝ)^(N+1)
  have geo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤4/9) (by norm_num)).mul_left a
  have lower (m : Nat) : 0≤term w (N+m) := (term_bounds w _ hw w1).1
  have bound (m : Nat) : term w (N+m)≤a*(4/9:ℝ)^m := by
    have h := (term_bounds w (N+m) hw w1).2
    rw [show N+m+1=N+1+m by omega,pow_add,←mul_assoc] at h
    exact h
  have summ := Summable.of_nonneg_of_le lower bound geo.summable
  refine ⟨summ,tsum_nonneg lower,?_⟩
  have cap := tsum_le_tsum bound summ geo.summable
  rw [geo.tsum_eq] at cap
  calc
    _ ≤ _ := cap
    _ = _ := by dsimp only [a]; ring

theorem product_tail (w : ℝ) (N : Nat) (hw : 0≤w) (w1 : w≤1) :
    HasProd (fun m : Nat => (f w (N+m))^((3:Nat)^(N+m+1)))
      (Real.exp (∑' m,term w (N+m))) := by
  have each (m : Nat) : Real.exp (term w (N+m))=(f w (N+m))^((3:Nat)^(N+m+1)) := by
    unfold term
    have cast : (3:ℝ)^(N+m+1)=((3^(N+m+1):Nat):ℝ) := by push_cast; rfl
    rw [cast,Real.exp_nat_mul,Real.exp_log (lt_of_lt_of_le zero_lt_one (f_bounds w (N+m) hw w1).1)]
  simpa only [Function.comp_def,each] using (tail w N hw w1).1.hasSum.rexp

theorem product_bounds (w : ℝ) (N : Nat) (hw : 0≤w) (w1 : w≤1) :
    let P := ∏' m : Nat,(f w (N+m))^((3:Nat)^(N+m+1))
    1≤P ∧ P≤Real.exp ((9/5:ℝ)*w^6*(4/9:ℝ)^(N+1)) := by
  dsimp only
  rw [(product_tail w N hw w1).tprod_eq]
  exact ⟨Real.one_le_exp (tail w N hw w1).2.1,Real.exp_le_exp.mpr (tail w N hw w1).2.2⟩

end
end WalkConvergence131
