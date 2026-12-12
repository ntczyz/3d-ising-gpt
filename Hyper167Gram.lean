import Hyper167
import Gate167Self
open Gate165 Grid166 Grid167 Vacuum166 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Hyper167

theorem code_ok (d : Port) (a : Shift) : ok (code ((false,d),a)) d := by
  have e (i : Face) : chi (code ((false,d),a)) (shape i) =
      spin (bit (false,d) i) := by rw [chi_sym,read_code]
  exact ⟨e .whole,e .east,e .north,e .up⟩

theorem same_tag (r t : Tag) :
    good (xorState (mask r) (mask t)) ↔ r=t := by
  unfold good
  simp only [chi_xor,read_mask]
  constructor
  · intro h
    refine unique_tag (fun i => ?_)
    calc
      _ = spin (bit r i) * (spin (bit t i))^2 := by rw [spin_sq,mul_one]
      _ = spin (bit t i) := by rw [sq,←mul_assoc,h,one_mul]
  · rintro rfl i
    rw [←sq,spin_sq]

theorem orthogonal (u r t : Tag) :
    (∑ a : Shift,chi (mask r) (code (u,a)) * chi (mask t) (code (u,a))) =
      if r=t then 16 else 0 := by
  have c (a : Shift) : chi (mask r) (code (u,a)) * chi (mask t) (code (u,a)) =
      chi (code (u,a)) (xorState (mask r) (mask t)) := by
    rw [chi_xor,chi_sym (mask r),chi_sym (mask t)]
  simp only [c,sum_test,same_tag]
  split
  · rename_i p
    subst t
    rw [chi_xor]
    have q : chi (mask u) (mask r)*chi (mask u) (mask r)=1 :=
      sign_sq (occupied (mask r)) (mask u)
    rw [q,mul_one]
  · rfl

def entry (K : ℝ) (d : Port) (r : Tag) (a : Shift) :=
  raw K (code ((false,d),a)) r * chi (mask r) (code ((false,d),a))

theorem gram (K : ℝ) (d : Port) (r t : Tag) :
    (∑ a : Shift,entry K d r a * entry K d t a) =
      if r=t then 16*(weight K r.1 d r.2)^2 else 0 := by
  simp only [entry,raw_of_ok K (code_ok d _)]
  simp_rw [mul_mul_mul_comm (weight K r.1 d r.2) _ (weight K t.1 d t.2)]
  rw [←mul_sum,orthogonal]
  split
  · rename_i p
    subst t
    ring
  · rw [mul_zero]

theorem origin_pos (K : ℝ) (r : Tag) : 0 < weight K r.1 0 r.2 := by
  change 0 < C K false (h r.1 1 r.2)*C K false (h r.1 3 r.2)*C K false (h r.1 7 r.2)
  exact mul_pos (mul_pos (cosh_pos _) (cosh_pos _)) (cosh_pos _)

theorem extracted (K : ℝ) (d : Port) (f : Tag → ℝ) (r : Tag) :
    (∑ a : Shift,(∑ t : Tag,f t * entry K d t a) * entry K d r a) =
      f r * (16*(weight K r.1 d r.2)^2) := by
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [←mul_sum,gram,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]

theorem signed_independent (K : ℝ) (f : Tag → ℝ)
    (q : ∀ a : Shift,(∑ t : Tag,f t * entry K 0 t a) = 0) (r : Tag) : f r = 0 := by
  have p := (extracted K 0 f r).symm
  simp only [q,zero_mul,sum_const_zero] at p
  exact (mul_eq_zero.mp p).resolve_right
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (origin_pos K r).ne'))

#print axioms orthogonal
#print axioms gram
#print axioms extracted
#print axioms signed_independent
end Hyper167
