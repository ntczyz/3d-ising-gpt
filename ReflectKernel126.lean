import ClosedThermal105

namespace Reflect126
open Matrix BigOperators Finset
noncomputable section
abbrev Spin (L : ℕ) := Fin L → Bool
def chi {L : ℕ} (H : Finset (Fin L)) (s : Spin L) := ∏ i∈H,Incident102.sign (s i)
def W (L : ℕ) (t : ℝ) (s r : Spin L) := ∏ i,(1+t*(Incident102.sign (s i)*Incident102.sign (r i)))
def mulK {V : Type*} (k B : Matrix V V ℝ) : Matrix V V ℝ := fun s r => k s r*B s r
def form {V : Type*} [Fintype V] (B : Matrix V V ℝ) (x : V → ℝ) :=
  ∑ s,∑ r,x s*B s r*x r
theorem quad {V : Type*} [Fintype V] (B : Matrix V V ℝ) (x : V → ℝ) :
    dotProduct (star x) (B.mulVec x) = form B x := by
  simp only [dotProduct,mulVec,form,Pi.star_apply,star_trivial,Finset.mul_sum,mul_assoc]
theorem expand (L : ℕ) (t : ℝ) (s r : Spin L) :
    W L t s r=∑ H∈(univ : Finset (Fin L)).powerset,t^H.card*chi H s*chi H r := by
  unfold W
  rw [show (∏ i,(1+t*(Incident102.sign (s i)*Incident102.sign (r i))))=
      LocalKernel105.weight univ (fun i => t*(Incident102.sign (s i)*Incident102.sign (r i))) from rfl,LocalKernel105.expand]
  apply Finset.sum_congr rfl
  intro H _
  simp [chi,LocalKernel105.mono,Finset.prod_mul_distrib,mul_assoc]

theorem fourier (L : ℕ) (t : ℝ) (B : Matrix (Spin L) (Spin L) ℝ) (x : Spin L → ℝ) :
    form (mulK (W L t) B) x=∑ H∈(univ : Finset (Fin L)).powerset,
      t^H.card*form B (fun s => chi H s*x s) := by
  unfold form mulK
  simp_rw [expand,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  conv_lhs => arg 2; intro s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _; ring

theorem peak (L : ℕ) (s r : Spin L) : W L 1 s r=if s=r then 2^L else 0 := by
  split_ifs with h
  · subst r
    have point (i : Fin L) : 1+1*(Incident102.sign (s i)*Incident102.sign (s i))=(2:ℝ) := by cases s i <;> norm_num [Incident102.sign]
    simp only [W,point,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (mem_univ i)
    cases a : s i <;> cases b : r i <;> simp_all [Incident102.sign]

theorem dominant {L : ℕ} {t : ℝ} (ht : 0≤t) (h1 : t≤1) (B : Matrix (Spin L) (Spin L) ℝ)
    (psd : ∀ y,0≤form B y) (x : Spin L → ℝ) :
    (2*t)^L*(∑ s,B s s*x s^2) ≤ form (mulK (W L t) B) x := by
  have lower : t^L*form (mulK (W L 1) B) x ≤ form (mulK (W L t) B) x := by
    rw [fourier,fourier,Finset.mul_sum]
    simp only [one_pow,one_mul]
    apply Finset.sum_le_sum
    intro H _
    apply mul_le_mul_of_nonneg_right
    · exact pow_le_pow_of_le_one ht h1 (by simpa using Finset.card_le_univ H)
    · exact psd _
  have value : form (mulK (W L 1) B) x=2^L*(∑ s,B s s*x s^2) := by
    unfold form mulK
    simp_rw [peak]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single s]
    · simp; ring
    · intro r _ h; simp [Ne.symm h]
    · simp
  rw [value] at lower
  convert lower using 1; rw [mul_pow]; ring

theorem symmW (L : ℕ) (t : ℝ) (s r : Spin L) : W L t s r=W L t r s := by
  apply Finset.prod_congr rfl; intro i _; rw [mul_comm (Incident102.sign (s i))]
theorem identity_floor (L : ℕ) (t : ℝ) (ht : 0≤t) (h1 : t≤1) (x : Spin L → ℝ) :
    (2*t)^L*(∑ s,x s^2)≤form (W L t) x := by
  let B : Matrix (Spin L) (Spin L) ℝ := fun _ _ => 1
  have h (y : Spin L → ℝ) : 0≤form B y := by
    have e : form B y=(∑ s,y s)^2 := by
      simp only [B,form,mul_one,pow_two,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [e]; exact sq_nonneg _
  have eqn : mulK (W L t) B=W L t := by ext i j; simp [mulK,B]
  simpa only [eqn,B,one_mul] using dominant ht h1 B h x
theorem strict_form {L : ℕ} {t : ℝ} (ht : 0<t) (h1 : t≤1) (B : Matrix (Spin L) (Spin L) ℝ)
    (psd : ∀ y,0≤form B y) (diag : ∀ s,0<B s s) (x : Spin L → ℝ) (hx : x≠0) :
    0<form (mulK (W L t) B) x := by
  apply lt_of_lt_of_le _ (dominant ht.le h1 B psd x)
  apply mul_pos (pow_pos (by positivity) _)
  obtain ⟨s,h⟩ := Function.ne_iff.mp hx
  apply Finset.sum_pos' (fun i _ => mul_nonneg (diag i).le (sq_nonneg _))
  exact ⟨s,mem_univ _,mul_pos (diag s) (sq_pos_of_ne_zero h)⟩
theorem invertible {L : ℕ} {t : ℝ} (ht : 0<t) (h1 : t≤1) (B : Matrix (Spin L) (Spin L) ℝ)
    (psd : ∀ y,0≤form B y) (diag : ∀ s,0<B s s) : (mulK (W L t) B).det≠0 := by
  apply isUnit_iff_ne_zero.mp
  rw [←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit]
  intro x y eqn
  by_contra ne
  have h := strict_form ht h1 B psd diag (x-y) (sub_ne_zero.mpr ne)
  rw [←quad,Matrix.mulVec_sub,eqn,sub_self,dotProduct_zero] at h
  exact lt_irrefl _ h
end
end Reflect126

#print axioms Reflect126.invertible