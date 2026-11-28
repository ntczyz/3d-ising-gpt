import ThinPaths105
import CoreLimit105

namespace PathSqueeze105
open BigOperators Filter
noncomputable section

def whole (N : ℕ) (u : ℝ) := ((1-4*u)⁻¹)^N
def repeated (N : ℕ) (u : ℝ) := whole N u-(1+4*u)^N
def back (N : ℕ) (u : ℝ) := 2*((N:ℝ)+1)*(u/(1-4*u))^2
def retain (N : ℕ) (u : ℝ) := (1+31*u^2)^(2*N)

theorem whole_bound (N : ℕ) (u S : ℝ) (hu : 0≤u) (tiny : u≤1/8) (scale : (N:ℝ)*u≤S) :
    whole N u ≤ Real.exp (8*S) := by
  have pos : 0<1-4*u := by linarith
  have i : (1-4*u)⁻¹ ≤ 1+8*u := by
    rw [inv_eq_one_div]
    apply (div_le_iff pos).2
    nlinarith [mul_nonneg hu (show 0≤1-8*u by linarith)]
  have exp := i.trans (by simpa [add_comm] using Real.add_one_le_exp (8*u))
  calc
    _ ≤ (Real.exp (8*u))^N := pow_le_pow_left (inv_nonneg.mpr pos.le) exp N
    _ = _ := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [scale])

theorem bern (N : ℕ) (v : ℝ) (hv : 0≤v) (small : v≤1) :
    1-(1-v)^N≤N*v := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have eq := pow_le_one n (sub_nonneg.mpr small) (show 1-v≤1 by linarith)
    nlinarith only [ih,mul_le_mul_of_nonneg_right eq hv]

theorem repeated_bound (N : ℕ) (u S : ℝ) (hu : 0≤u) (tiny : u≤1/8) (scale : (N:ℝ)*u≤S) :
    repeated N u ≤ Real.exp (8*S)*(16*S*u) := by
  have pp : 0<1-4*u := by linarith
  have v : 16*u^2≤1 := by nlinarith [mul_nonneg (show 0≤1-4*u by linarith) (show 0≤1+4*u by linarith)]
  have fact : (1+4*u)^N = whole N u * (1-16*u^2)^N := by
    unfold whole
    rw [←mul_pow]
    congr 1
    field_simp
    ring
  rw [repeated,fact,←mul_one_sub]
  have b := bern N (16*u^2) (by positivity) v
  exact mul_le_mul (whole_bound _ _ _ hu tiny scale)
    (b.trans (by nlinarith only [mul_le_mul_of_nonneg_right scale hu]))
    (sub_nonneg.mpr (pow_le_one N (sub_nonneg.mpr v) (by nlinarith))) (Real.exp_nonneg _)

theorem retain_bound (N : ℕ) (u S : ℝ) (hu : 0≤u) (scale : (N:ℝ)*u≤S) :
    1≤retain N u ∧ retain N u≤Real.exp (62*S*u) := by
  have e := Real.add_one_le_exp (31*u^2)
  have pos : 0≤1+31*u^2 := by positivity
  refine ⟨one_le_pow_of_one_le (by nlinarith) _,?_⟩
  calc
    _ ≤ (Real.exp (31*u^2))^(2*N) := pow_le_pow_left pos (by linarith) _
    _ = _ := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by apply Real.exp_le_exp.mpr; push_cast; nlinarith only [mul_le_mul_of_nonneg_right scale hu]

theorem back_bound (N : ℕ) (u S : ℝ) (hu : 0≤u) (tiny : u≤1/8) (scale : (N:ℝ)*u≤S) :
    0≤back N u ∧ back N u≤8*(S+1)*u := by
  have pp : 0<1-4*u := by linarith
  have div : u/(1-4*u) ≤ 2*u := (div_le_iff pp).2 (by
    nlinarith [mul_nonneg hu (show 0≤1-8*u by linarith)])
  have sq := mul_self_le_mul_self (div_nonneg hu pp.le) div
  refine ⟨by unfold back; positivity,?_⟩
  unfold back
  nlinarith only [mul_le_mul_of_nonneg_left sq (show 0≤2*((N:ℝ)+1) by positivity),
    mul_le_mul_of_nonneg_right scale hu,mul_nonneg hu (show 0≤1-u by linarith)]

theorem squeeze {A : Type*} (l : Filter A) (N : A → ℕ) (u C : A → ℝ) (s S : ℝ)
    (hN : Tendsto N l atTop) (hu : Tendsto u l (nhds 0))
    (hNu : Tendsto (fun z => (N z:ℝ)*u z) l (nhds s))
    (bounds : ∀ᶠ z in l,0≤u z ∧ (N z:ℝ)*u z≤S)
    (micro : ∀ᶠ z in l, let k := CoreLimit105.core (N z) (u z)
      let q := back (N z) (u z)
      k/retain (N z) (u z)≤C z ∧
        C z≤k+repeated (N z) (u z)+whole (N z) (u z)*(q/(1-q))) :
    Tendsto C l (nhds (RealGram104.value s)) := by
  have core := CoreLimit105.core_limit l N u s S hN hu hNu bounds
  rw [CoreLimit105.identify] at core
  have rt : Tendsto (fun z => retain (N z) (u z)) l (nhds 1) := by
    have ex : Tendsto (fun z => Real.exp (62*S*u z)) l (nhds 1) := by
      simpa using Real.continuous_exp.continuousAt.tendsto.comp (hu.const_mul (62*S))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ex
    · filter_upwards [bounds] with z h using (retain_bound _ _ _ h.1 h.2).1
    · filter_upwards [bounds] with z h using (retain_bound _ _ _ h.1 h.2).2
  let B := Real.exp (8*S)*(16*S+16*(S+1))
  have lo := core.div rt (by norm_num)
  have hi := core.add (hu.const_mul B)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lo) (by simpa using hi)
  · filter_upwards [micro] with z h using h.1
  · have small : ∀ᶠ z in l,8*(S+1)*u z < 1/2 := by
      exact (hu.const_mul (8*(S+1))).eventually (gt_mem_nhds (by simp))
    filter_upwards [micro,bounds,hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),small] with z h b t sm
    have q := back_bound (N z) (u z) S b.1 t.le b.2
    have denom : 0<1-back (N z) (u z) := by linarith
    have frac : back (N z) (u z)/(1-back (N z) (u z))≤2*back (N z) (u z) :=
      (div_le_iff denom).2 (by nlinarith [mul_nonneg q.1 (show 0≤1-2*back (N z) (u z) by linarith)])
    have prod := mul_le_mul (whole_bound _ _ _ b.1 t.le b.2)
      (frac.trans (mul_le_mul_of_nonneg_left q.2 (by norm_num : (0:ℝ)≤2)))
      (div_nonneg q.1 denom.le) (Real.exp_nonneg _)
    have rep := repeated_bound (N z) (u z) S b.1 t.le b.2
    have H := h.2
    change C z≤CoreLimit105.core (N z) (u z)+B*u z
    dsimp only [B]
    linarith only [H,prod,rep]

end
end PathSqueeze105


