import Fold149
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Tile148 Fold149 Finset
open scoped BigOperators
namespace Fold149Pure
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Cfg (I : Type*) := Config I
def empty : Cfg I := fun _ => false
def vol (I : Type*) [Fintype I] [DecidableEq I] : ℝ := Fintype.card (Cfg I)

theorem vol_pos (I : Type*) [Fintype I] [DecidableEq I] : 0 < vol I := by
  letI : Nonempty (Cfg I) := ⟨empty⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

@[simp] theorem empty_left (x : Cfg I) : toggle empty x=x := by
  funext i
  simp [toggle,empty]

@[simp] theorem empty_right (x : Cfg I) : toggle x empty=x := by
  funext i
  simp [toggle,empty]

@[simp] theorem double (x : Cfg I) : toggle x x=empty := by
  funext i
  simp [toggle,empty]

theorem add_comm (x y : Cfg I) : toggle x y=toggle y x := by
  funext i
  simp only [toggle]
  cases x i <;> cases y i <;> rfl

theorem add_assoc (x y z : Cfg I) :
    toggle (toggle x y) z=toggle x (toggle y z) := by
  funext i
  simp only [toggle]
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem shift (p : Cfg I) (f : Cfg I → ℝ) :
    ∑ y, f (toggle p y) = ∑ y, f y := by
  have hinv : Function.Involutive (toggle p) := by
    intro y
    rw [← add_assoc,double,empty_left]
  exact Fintype.sum_equiv (Equiv.ofBijective (toggle p) hinv.bijective) _ _ (fun _ => rfl)

@[simp] theorem walsh_empty (x : Cfg I) : walsh empty x=1 := by
  simp [walsh,empty]

theorem walsh_symm (x y : Cfg I) : walsh x y = walsh y x := by
  apply prod_congr rfl
  intro i _
  have h : ∀ a b : Bool, (if a then spin b else 1)=(if b then spin a else 1) := by
    intro a b
    cases a <;> cases b <;> rfl
  exact h _ _

theorem char_prod (a x y : Cfg I) : walsh a (toggle x y) = walsh a x*walsh a y := by
  rw [walsh_symm a, ← xor_product, walsh_symm x a, walsh_symm y a]

theorem char_sq (a x : Cfg I) : walsh a x * walsh a x = 1 := by
  rw [xor_product,double,walsh_empty]

theorem char_le (a x : Cfg I) : walsh a x ≤ 1 := by
  nlinarith [char_sq a x]

theorem char_sum (x : Cfg I) :
    (∑ a, walsh a x) = if x=empty then vol I else 0 := by
  by_cases h : x=empty
  · rw [if_pos h,h]
    simp [walsh,empty,vol,spin]
  rw [if_neg h]
  have hp := Finset.prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i b => if b then spin (x i) else (1:ℝ))
  rw [Fintype.piFinset_univ] at hp
  unfold walsh
  rw [← hp]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have he : x i = true := by
    cases eq : x i
    · exact (hi eq).elim
    · rfl
  simp [Fintype.sum_bool,he,spin]

theorem orthogonal (x y : Cfg I) :
    (∑ a, walsh a x * walsh a y) = if x=y then vol I else 0 := by
  simp only [← char_prod,char_sum]
  have eq : toggle x y=empty ↔ x=y := by
    constructor
    · intro h
      have e := congrArg (toggle x) h
      rw [← add_assoc,double,empty_left,empty_right] at e
      exact e.symm
    · intro h
      rw [h,double]
  simp only [eq]

theorem invert (f : Cfg I → ℝ) (x : Cfg I) :
    (∑ a, source f a * walsh a x) = vol I*f x := by
  simp only [source,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum, orthogonal]
  simp [mul_comm]

theorem convolution (f g : Cfg I → ℝ) (a : Cfg I) :
    (∑ b, source f b * source g (toggle a b)) =
    vol I * source (fun x => f x*g x) a := by
  have he : ∀ b, source f b * source g (toggle a b) =
      ∑ x, (source f b * walsh b x)*(g x*walsh a x) := by
    intro b
    unfold source
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← xor_product]
    ring
  simp only [he]
  rw [sum_comm]
  simp only [← Finset.sum_mul,invert]
  unfold source
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  ring

def sectionWeight (v : Cfg I → ℝ) (g x : Cfg I) := v x * v (toggle x g)
def C (v : Cfg I → ℝ) (a g : Cfg I) := source (sectionWeight v g) a

theorem ambiguity (v : Cfg I → ℝ) (a b : Cfg I) :
    source (C v a) b = source v b * source v (toggle a b) := by
  have line : ∀ x, ∑ g, v (toggle x g)*walsh b g = walsh b x * source v b := by
    intro x
    rw [← shift x (fun g => v (toggle x g)*walsh b g)]
    simp only [← add_assoc,double,empty_left,char_prod]
    unfold source
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  conv_lhs => simp only [C,source,sectionWeight,Finset.sum_mul]
  rw [sum_comm]
  change _ = source v b * ∑ x, v x * walsh (toggle a b) x
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = (v x*walsh a x)*∑ g, v (toggle x g)*walsh b g := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [line,← xor_product]; ring

theorem spectral_dominance (v : Cfg I → ℝ) (h : ∀ a g, 0 ≤ C v a g) (a b : Cfg I) :
    source v b * source v (toggle a b) ≤ source v empty * source v a := by
  rw [← ambiguity]
  have he := ambiguity v a empty
  rw [empty_right] at he
  rw [← he]
  apply Finset.sum_le_sum
  intro g _
  exact mul_le_mul_of_nonneg_left (by rw [walsh_empty]; exact char_le _ _) (h a g)

theorem positive_source (v : Cfg I → ℝ) (h : ∀ a g, 0 ≤ C v a g)
    (hp : 0 < source v empty) (a : Cfg I) : 0 ≤ source v a := by
  have he := ambiguity v a empty
  rw [empty_right] at he
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← he]
  apply Finset.sum_nonneg
  intro g _
  simp [walsh_empty,h a g]

theorem recover_root (v : Cfg I → ℝ) (h : ∀ a g, 0 ≤ C v a g)
    (hp : 0 < source v empty) (b : Cfg I) :
    Real.sqrt (source (C v empty) b) = source v b := by
  rw [ambiguity,empty_left,← sq,Real.sqrt_sq (positive_source v h hp b)]

theorem recover (v : Cfg I → ℝ) (h : ∀ a g, 0 ≤ C v a g)
    (hp : 0 < source v empty) (a g : Cfg I) :
    vol I * C v a g = ∑ b, Real.sqrt (source (C v empty) b) *
      Real.sqrt (source (C v empty) (toggle a b)) * walsh b g := by
  rw [← invert (C v a)]
  simp only [recover_root v h hp]
  simp only [ambiguity]

theorem section_as_cross (v : Cfg I → ℝ) (a g h : Cfg I) :
    source (fun x => sectionWeight v h x * sectionWeight v (toggle h g) x) a =
      ∑ x, (v x)^2 * walsh a x * sectionWeight v g (toggle x h) := by
  apply sum_congr rfl
  intro x _
  simp only [sectionWeight,add_assoc]
  ring

theorem defect (v : Cfg I → ℝ) (a g : Cfg I) :
    vol I * (C v a empty * C v empty g - C v a g * C v empty empty) =
      ∑ h, (1-walsh a h) * ∑ b, C v b h * C v (toggle a b) (toggle h g) := by
  have eq : ∀ h, (∑ b, C v b h * C v (toggle a b) (toggle h g)) =
      vol I * (∑ x, (v x)^2 * walsh a x * sectionWeight v g (toggle x h)) := by
    intro h
    rw [← section_as_cross]
    exact convolution _ _ _
  simp only [eq]
  conv_rhs =>
    arg 2
    ext h
    rw [mul_left_comm (1-walsh a h)]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [sum_comm]
  have c0 : C v empty empty = ∑ x, v x^2 := by simp [C,source,sectionWeight,sq]
  have ca : C v a empty = ∑ x, v x^2*walsh a x := by simp [C,source,sectionWeight,sq]
  rw [c0,ca,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have gg := shift x (sectionWeight v g)
  have ag := shift x (fun y => sectionWeight v g y*walsh a y)
  have h0 : C v empty g=∑ h,sectionWeight v g (toggle x h) := by
    rw [gg]
    simp [C,source]
  have h1 : C v a g=∑ h,sectionWeight v g (toggle x h)*walsh a (toggle x h) :=
    ag.symm
  rw [h0,h1,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [char_prod]
  ring

theorem mixed_bound (v : Cfg I → ℝ) (h : ∀ a g, 0 ≤ C v a g) (a g : Cfg I) :
    C v a g*C v empty empty ≤ C v a empty*C v empty g := by
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ (vol_pos I)
  rw [defect]
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg (sub_nonneg.mpr (char_le _ _))
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h _ _) (h _ _)

#print axioms spectral_dominance
#print axioms positive_source
#print axioms recover_root
#print axioms recover
#print axioms defect
#print axioms mixed_bound
#print axioms invert
#print axioms convolution
#print axioms ambiguity
end
end Fold149Pure

