import Fold152Split
open Finset
open scoped BigOperators
noncomputable section
namespace Fold152
variable {I E : Type*} [DecidableEq I] [Fintype I]
local notation "S" => Finset I

theorem inter_compl (A P : S) : A∩Pᶜ = A\P := by ext; simp

theorem chi_parts (A P x : S) : chi A x = chi (A∩P) x*chi (A∩Pᶜ) x := by
  have e : A∩Pᶜ=A\(A∩P) := by ext; simp
  rw [e,mul_comm]
  exact (prod_sdiff (inter_subset_left A P)).symm

theorem chi_on (A P : S) : chi A P = chi (A∩P) univ := by
  have l : chi (A∩P) P=chi (A∩P) univ := prod_congr rfl
    (fun i hi => by simp [spin,(mem_inter.mp hi).2])
  have r : chi (A∩Pᶜ) P=1 := prod_eq_one
    (fun i hi => by simp [spin,mem_compl.mp (mem_inter.mp hi).2])
  rw [chi_parts A P,l,r,mul_one]

theorem mag_parts (A P x : S) : mag A x = mag (A∩P) x+mag (A∩Pᶜ) x := by
  have e : A∩Pᶜ=A\(A∩P) := by ext; simp
  rw [e,add_comm]
  exact (sum_sdiff (inter_subset_left A P)).symm

theorem mag_flip (A P x : S) : mag A (flip Pᶜ x) = mag (A∩P) x-mag (A∩Pᶜ) x := by
  have l : mag (A∩P) (flip Pᶜ x)=mag (A∩P) x := sum_congr rfl
    (fun i hi => by rw [(spin_char i).mult]; simp [spin,(mem_inter.mp hi).2])
  have r : mag (A∩Pᶜ) (flip Pᶜ x)= - mag (A∩Pᶜ) x := by
    unfold mag
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [(spin_char i).mult]
    by_cases hx : i∈x <;> simp [spin,mem_compl.mp (mem_inter.mp hi).2,hx]
  rw [mag_parts A P,l,r,sub_eq_add_neg]

theorem mean_neg (w f : S → ℝ) : mean w (fun x => - f x)= - mean w f := by
  simp [mean,moment,sum_neg_distrib,neg_div]

theorem mean_scale (w f : S → ℝ) (c : ℝ) : mean w (fun x => c*f x) = c*mean w f := by
  unfold mean moment
  simp only [mul_left_comm _ c,←mul_sum,mul_div_assoc]

theorem mean_unit {w : S → ℝ} (hw : ∀ x,0<w x) : mean w (fun _ => 1)=1 := by
  unfold mean moment
  simp only [mul_one]
  exact div_self (Zpos hw).ne'

def side (a : S → S → ℝ) (A P : S) := mean (a P) (mag (A∩P))
def other (b : S → S → ℝ) (A P : S) := mean (b P) (mag (A∩Pᶜ))
def gap (a b : S → S → ℝ) (A P : S) :=
  (1-chi A Pᶜ)*(mean (a P) (chi (A∩P))*mean (b P) (chi (A∩Pᶜ)))

variable {H u : Finset I → ℝ} {a b : Finset I → Finset I → ℝ}

theorem Split.gap (h : Split H u a b) (A : S) :
    mean H (chi A)-mean u (chi A)=mean (colors a b) (Fold152.gap a b A) := by
  rw [sub_eq_add_neg,←mean_neg]
  apply h.project
  intro P
  have q (x) : a P x*b P x*(chi A x+ -chi A (flip Pᶜ x)) =
      (1-chi A Pᶜ)*(a P x*b P x*(chi (A∩P) x*chi (A∩Pᶜ) x)) := by
    rw [(chi_char A).mult,chi_parts A P x]
    ring
  have t := split_mom (h.left P) (h.right P) (local_chi (inter_subset_right A P))
    (local_chi (inter_subset_right A Pᶜ)) (h.ap P) (h.bp P)
  simp only [q,←mul_sum]
  rw [mul_assoc,t]
  unfold Fold152.gap colors
  ring

theorem Split.plus (h : Split H u a b) (A : S) :
    mean H (mag A)+mean u (mag A)=2*mean (colors a b) (side a A) := by
  rw [←mean_scale]
  apply h.project
  intro P
  have q (x) : a P x*b P x*(mag A x+mag A (flip Pᶜ x)) =
      2*(a P x*b P x*(mag (A∩P) x*1)) := by
    rw [mag_flip,mag_parts A P x]
    ring
  have t := split_mom (h.left P) (h.right P) (local_mag (inter_subset_right A P))
    (show LocalTo Pᶜ (fun _ => 1) from fun _ _ _ => rfl) (h.ap P) (h.bp P)
  simp only [q,←mul_sum]
  rw [mul_assoc,t,mean_unit (h.bp P)]
  unfold side colors
  ring

theorem Split.minus (h : Split H u a b) (A : S) :
    mean H (mag A)-mean u (mag A)=2*mean (colors a b) (other b A) := by
  rw [sub_eq_add_neg,←mean_neg,←mean_scale]
  apply h.project
  intro P
  have q (x) : a P x*b P x*(mag A x+ -mag A (flip Pᶜ x)) =
      2*(a P x*b P x*(1*mag (A∩Pᶜ) x)) := by
    rw [mag_flip,mag_parts A P x]
    ring
  have t := split_mom (h.left P) (h.right P)
    (show LocalTo P (fun _ => 1) from fun _ _ _ => rfl)
    (local_mag (inter_subset_right A Pᶜ)) (h.ap P) (h.bp P)
  simp only [q,←mul_sum]
  rw [mul_assoc,t,mean_unit (h.ap P)]
  unfold other colors
  ring

#print axioms Split.gap
#print axioms Split.plus
#print axioms Split.minus
end Fold152
