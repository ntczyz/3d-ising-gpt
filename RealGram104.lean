import CutBessel104
import BesselSample104

namespace RealGram104
open BigOperators ENNReal
open CutBessel104 (atom coeff profile)
noncomputable section

def value (x : ℝ) := (∑' n : ℕ, (atom x n)^2)^2
def wave (x : ℝ) (p : ℤ × ℤ) := (profile x p).toReal

theorem atoms (x : ℝ) : Summable (fun n => (atom x n)^2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (Real.summable_pow_div_factorial (x^2))
  intro n
  have h : (1:ℝ)≤Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hn := Nat.factorial_pos n
  unfold atom
  have poweq : (x^n)^2=(x^2)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm n 2]
  rw [div_pow,poweq]
  apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hn)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (le_trans zero_le_one h)]

theorem of_value (x : ℝ) (hx : 0≤x) :
    ENNReal.ofReal (value x) = (∑' n : ℕ, coeff x n ^ 2)^2 := by
  unfold value
  rw [ENNReal.ofReal_pow (tsum_nonneg (fun _ => sq_nonneg _)),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (atoms x)]
  congr 1
  exact tsum_congr (fun n => ENNReal.ofReal_pow (show 0≤atom x n by unfold atom; positivity) 2)

theorem real_gram (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    HasSum (fun p => wave x p*wave y p) (value (x+y)) := by
  let f := fun p => profile x p*profile y p
  have eq : ∑' p, f p=ENNReal.ofReal (value (x+y)) :=
    (CutBessel104.planar_gram x y hx hy).symm.trans (of_value _ (add_nonneg hx hy)).symm
  have ntop : (∑' p, f p)≠⊤ := eq ▸ ENNReal.ofReal_ne_top
  have sm := ENNReal.summable_toReal ntop
  have lifted := ENNReal.ofReal_tsum_of_nonneg (f:=fun p => (f p).toReal)
    (fun _ => ENNReal.toReal_nonneg) sm
  simp only [ENNReal.ofReal_toReal (ENNReal.ne_top_of_tsum_ne_top ntop _),eq] at lifted
  have vpos : 0≤value (x+y) := sq_nonneg _
  have ts : ∑' p, (f p).toReal=value (x+y) :=
    by simpa only [ENNReal.toReal_ofReal (tsum_nonneg (fun _ => ENNReal.toReal_nonneg)),ENNReal.toReal_ofReal vpos] using congrArg ENNReal.toReal lifted
  rw [←ts]
  simpa only [f,wave,ENNReal.toReal_mul] using sm.hasSum

theorem ray_mode (x : ℝ) (hx : 0≤x) (k : ℕ) :
    CutBessel104.mode (coeff x) (k:ℤ) = ENNReal.ofReal (BesselSample104.scaled k x/(k.factorial:ℝ)) := by
  have nn (j) := (BesselSample104.correction_bound k j x).1
  have summ := Summable.of_nonneg_of_le nn (fun j => (BesselSample104.correction_bound k j x).2)
    (Real.summable_pow_div_factorial (x^2))
  have hp : 0≤x^k/(k.factorial:ℝ) := by positivity
  have eq (j : ℕ) :
      x^k/(k.factorial:ℝ)*BesselSample104.correction k x j = atom x (j+k)*atom x j := by
    unfold BesselSample104.correction atom
    rw [pow_add,←pow_mul,Nat.mul_comm 2 j,pow_mul]
    rw [Nat.add_comm k j]
    field_simp
    ring
  unfold BesselSample104.scaled CutBessel104.mode
  rw [mul_div_right_comm,←tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg hp (nn j)) (summ.mul_left _)]
  apply tsum_congr
  intro j
  rw [eq,ENNReal.ofReal_mul (show 0≤atom x (j+k) by unfold atom; positivity)]
  simp [coeff,Int.toNat_of_nonpos (show -(k:ℤ)≤0 by omega)]

theorem ray_wave (x : ℝ) (hx : 0≤x) (k : ℕ) :
    wave x ((k:ℤ),0) =
      BesselSample104.scaled k x/(k.factorial:ℝ)*BesselSample104.scaled 0 x := by
  have nn (j) : 0≤BesselSample104.scaled j x :=
    (pow_nonneg hx _).trans (BesselSample104.scaled_bounds _ _ hx).1
  unfold wave profile
  rw [ray_mode x hx k,show (0:ℤ)=(↑(0:ℕ):ℤ) by rfl,ray_mode x hx 0,ENNReal.toReal_mul]
  have hq : 0≤BesselSample104.scaled k x/(k.factorial:ℝ) := div_nonneg (nn _) (by positivity)
  rw [ENNReal.toReal_ofReal hq]
  simp [ENNReal.toReal_ofReal (nn 0)]

private theorem finite_has {A I : Type*} (s : Finset I) (f : I → A → ℝ) (v : I → ℝ)
    (h : ∀ i,HasSum (f i) (v i)) : HasSum (fun p => s.sum (fun i => f i p)) (s.sum v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasSum_zero : HasSum (fun _ : A => (0:ℝ)) 0)
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (h a).add ih

theorem strict_quadratic (m : ℕ) (x : ℕ → ℝ) (hx : ∀ i,0<x i) (inc : StrictMono x)
    (c : ℕ → ℝ) (last : c m≠0) :
    0 < ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
      (c i*c j)*value (x i+x j) := by
  let s := Finset.range (m+1)
  let U (p : ℤ × ℤ) := ∑ i ∈ s,c i*wave (x i) p
  let Q := ∑ i ∈ s, ∑ j ∈ s,(c i*c j)*value (x i+x j)
  have series : HasSum (fun p => U p^2) Q := by
    have h := finite_has s _ _ (fun i => finite_has s _ _ (fun j =>
      (real_gram (x i) (x j) (hx _).le (hx _).le).mul_left (c i*c j)))
    convert h using 1
    funext p
    dsimp only [U]
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have exists_ray : ∃ k : ℕ,U ((k:ℤ),0) ≠ 0 := by
    by_contra! none
    have rel (k : ℕ) : ∑ i ∈ s,(c i*BesselSample104.scaled 0 (x i))*BesselSample104.scaled k (x i)=0 := by
      have h := none k
      dsimp only [U] at h
      simp only [ray_wave _ (hx _).le] at h
      have prod := congrArg (fun y : ℝ => y*k.factorial) h
      simp only [Finset.sum_mul,zero_mul] at prod
      rw [←prod]
      apply Finset.sum_congr rfl
      intro i _
      field_simp
      ring
    have impossible := BesselSample104.independent m x hx inc _ rel
    have pos : 0 < BesselSample104.scaled 0 (x m) :=
      (pow_pos (hx _) 0).trans_le (BesselSample104.scaled_bounds 0 _ (hx _).le).1
    exact (mul_ne_zero last pos.ne') impossible
  obtain ⟨k,hk⟩ := exists_ray
  have sub := le_tsum series.summable ((k:ℤ),0) (fun p _ => sq_nonneg (U p))
  rw [series.tsum_eq] at sub
  exact (sq_pos_of_ne_zero hk).trans_le sub

theorem positive_definite (m : ℕ) (x : ℕ → ℝ) (hx : ∀ i,0<x i) (inc : StrictMono x)
    (c : ℕ → ℝ) (nonzero : ∃ i≤m, c i≠0) :
    0 < ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
      (c i*c j)*value (x i+x j) := by
  induction m with
  | zero =>
    obtain ⟨i,hi,h⟩ := nonzero
    have eq : i=0 := by omega
    exact strict_quadratic 0 x hx inc c (eq ▸ h)
  | succ m ih =>
    by_cases h : c (m+1)=0
    · have old : ∃ i≤m,c i≠0 := by
        obtain ⟨i,hi,hc⟩ := nonzero
        have ne : i≠m+1 := fun e => hc (e ▸ h)
        exact ⟨i,by omega,hc⟩
      simpa [Finset.sum_range_succ,h] using ih old
    · exact strict_quadratic _ x hx inc c h

end
end RealGram104


