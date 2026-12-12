import Fold152Project
open Finset
open scoped BigOperators
noncomputable section
namespace Fold152
variable {I E : Type*} [DecidableEq I] [Fintype I]
local notation "S" => Finset I

theorem mag_cone (A : S) : Cone (mag A) := by
  induction A using Finset.induction_on with
  | empty => simpa [mag] using (Cone.const (I:=I) 0 (le_refl _))
  | @insert i A hi ih =>
    rw [show mag (insert i A)=(fun x => spin i x+mag A x) by funext x; simp [mag,hi]]
    exact (Cone.atom (spin_char i)).add ih

theorem Ferro.mean_pos {w f : S → ℝ} (hw : Ferro w) (hf : Cone f) : 0≤mean w f :=
  div_nonneg (hw.first hf) (Zpos hw.pos).le

theorem mean_mag (w : S → ℝ) (A : S) : mean w (mag A)=∑ i∈A,mean w (spin i) := by
  unfold mean moment mag
  simp only [mul_sum,←sum_div]
  rw [sum_comm]

theorem Ferro.mag_le {w : S → ℝ} (hw : Ferro w) {A B : S} (h : A⊆B) :
    mean w (mag A)≤mean w (mag B) := by
  rw [mean_mag,mean_mag]
  exact sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw.mean_pos (Cone.atom (spin_char i)))

theorem bound_point {a b : S → S → ℝ} (ha : ∀ P, Good (a P)) (hb : ∀ P, Good (b P))
    (A P : S) (evenA : chi A univ=1) :
    0≤gap a b A P ∧ gap a b A P ≤ 2*(side a A P*other b A P) := by
  have ap (C : S) := (ha P).toFerro.mean_pos (Cone.atom (chi_char C))
  have bp (C : S) := (hb P).toFerro.mean_pos (Cone.atom (chi_char C))
  have am : 0≤side a A P := (ha P).toFerro.mean_pos (mag_cone _)
  have bm : 0≤other b A P := (hb P).toFerro.mean_pos (mag_cone _)
  rcases (chi_char A).sign Pᶜ with e|e
  · simp only [gap,e,sub_self,zero_mul]
    exact ⟨le_refl _,mul_nonneg (by norm_num) (mul_nonneg am bm)⟩
  have o : chi (A∩Pᶜ) univ= -1 := (chi_on _ _).symm.trans e
  rw [chi_parts A P univ,o,mul_neg_one] at evenA
  have p : chi (A∩P) univ= -1 := by linarith
  have v := mul_le_mul ((ha P).odd _ p) ((hb P).odd _ o) (bp _) am
  unfold gap
  rw [e,show (1:ℝ)- -1=2 by norm_num]
  exact ⟨mul_nonneg (by norm_num) (mul_nonneg (ap _) (bp _)),
    mul_le_mul_of_nonneg_left v (by norm_num)⟩

theorem mean_mono {w f g : S → ℝ} (hw : ∀ P,0<w P) (h : ∀ P,f P≤g P) :
    mean w f≤mean w g := div_le_div_of_nonneg_right
      (sum_le_sum (fun P _ => mul_le_mul_of_nonneg_left (h P) (hw P).le)) (Zpos hw).le

variable {H u : Finset I → ℝ} {a b : Finset I → Finset I → ℝ}

theorem Split.bound (h : Split H u a b) (ha : ∀ P, Good (a P)) (hb : ∀ P, Good (b P))
    (lat : Lattice (colors a b)) (A : S) (evenA : chi A univ=1)
    (ma : Monotone (side a A)) (mb : Antitone (other b A)) :
    0≤mean H (chi A)-mean u (chi A) ∧
      mean H (chi A)-mean u (chi A) ≤ (mean H (mag A)^2-mean u (mag A)^2)/2 := by
  have ap (P : S) : 0≤side a A P := (ha P).toFerro.mean_pos (mag_cone _)
  have bp (P : S) : 0≤other b A P := (hb P).toFerro.mean_pos (mag_cone _)
  rw [h.gap]
  constructor
  · exact div_nonneg (sum_nonneg (fun P _ => mul_nonneg (h.pos P).le
      (bound_point ha hb A P evenA).1)) (Zpos h.pos).le
  refine le_trans (mean_mono h.pos (fun P => (bound_point ha hb A P evenA).2)) ?_
  rw [mean_scale]
  refine le_trans (mul_le_mul_of_nonneg_left (reverse_fkg h.pos lat ap bp ma mb)
    (show (0:ℝ) ≤ 2 by norm_num)) (le_of_eq ?_)
  have eq := congrArg₂ (· * ·) (h.plus A) (h.minus A)
  dsimp only at eq
  change 2*(mean (colors a b) (side a A)*mean (colors a b) (other b A))= _
  linarith only [eq]

variable [Fintype E] [DecidableEq E]

theorem side_inc {v : E → S → ℝ} (hv : ∀ e, Factor (v e)) (T : E → S) (A : S) :
    Monotone (side (onSet v T) A) := by
  intro P Q h
  have q : Ferro (onSet v T Q) := (block_factor hv _).toFerro
  exact le_trans (onSet_inc hv T (mag_cone (A∩P)) h) (q.mag_le (inter_subset_inter (Subset.refl A) h))

theorem combined {v w : E → S → ℝ} {T : E → S} (hv : ∀ e, Good (v e)) (hw : ∀ e, Good (w e))
    (h : Split H u (onSet v T) (fun P => onSet w T Pᶜ)) (A : S) (evenA : chi A univ=1) :
    0≤mean H (chi A)-mean u (chi A) ∧
      mean H (chi A)-mean u (chi A) ≤ (mean H (mag A)^2-mean u (mag A)^2)/2 := by
  have vf := fun e => (hv e).toFactor
  have wf := fun e => (hw e).toFactor
  exact h.bound (fun _ => Good.block hv _) (fun _ => Good.block hw _)
    (color_lat vf wf T) A evenA (side_inc vf T A)
    (fun _ _ pq => side_inc wf T A (compl_le_compl pq))

#print axioms bound_point
#print axioms Split.bound
#print axioms combined
end Fold152
