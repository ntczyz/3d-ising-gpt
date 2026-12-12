import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
open scoped BigOperators
noncomputable section
namespace Fold152
variable {I : Type*} [DecidableEq I]

theorem marginal {s : Finset I} {i : I} (hi : i∉s) (f : Finset I → ℝ) :
    (∑ x ∈ (insert i s).powerset, f x) =
    ∑ x ∈ s.powerset, (f x+f (insert i x)) := by
  have absent (x : Finset I) (hx : x∈s.powerset) : i∉x :=
    fun h => hi (mem_powerset.mp hx h)
  have d : Disjoint s.powerset (s.powerset.image (insert i)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact absent _ hx (mem_insert_self ..)
  rw [powerset_insert,sum_union d,sum_image,sum_add_distrib]
  intro x hx y hy e
  have u := congrArg (fun a : Finset I => a.erase i) e
  simpa [absent x hx,absent y hy] using u

theorem cross4 (x y a b : ℝ) (hx : x≤a) (hy : y≤a)
    (ap : 0≤a) (bp : 0≤b) (prod : x*y≤a*b) : x+y≤a+b := by
  rcases ap.eq_or_lt with e|pos
  · linarith
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [prod,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem four (s : Finset I) (a b c d : Finset I → ℝ)
    (pos : ∀ x, 0≤a x ∧ 0≤b x ∧ 0≤c x ∧ 0≤d x)
    (h : ∀ x ⊆ s, ∀ y ⊆ s, a x*b y ≤ c (x∪y)*d (x∩y)) :
    (∑ x ∈ s.powerset,a x)*(∑ x ∈ s.powerset,b x) ≤
      (∑ x ∈ s.powerset,c x)*(∑ x ∈ s.powerset,d x) := by
  induction s using Finset.induction_on generalizing a b c d with
  | empty => simpa using h ∅ (by simp) ∅ (by simp)
  | @insert i s hi ih =>
    rw [marginal hi,marginal hi,marginal hi,marginal hi]
    apply ih
    · intro x
      obtain ⟨u,v,w,t⟩ := pos x
      obtain ⟨u',v',w',t'⟩ := pos (insert i x)
      exact ⟨add_nonneg u u',add_nonneg v v',add_nonneg w w',add_nonneg t t'⟩
    intro x hx y hy
    have n : i∉x := fun e => hi (hx e)
    have m : i∉y := fun e => hi (hy e)
    have x0 := hx.trans (subset_insert i s)
    have y0 := hy.trans (subset_insert i s)
    have x1 := insert_subset_insert i hx
    have y1 := insert_subset_insert i hy
    have h00 := h _ x0 _ y0
    have h01 := h _ x0 _ y1
    have h10 := h _ x1 _ y0
    have h11 := h _ x1 _ y1
    have u1 : x∪insert i y = insert i (x∪y) := by ext; simp
    have u2 : insert i x∪y = insert i (x∪y) := by ext; simp
    have u3 : insert i x∪insert i y = insert i (x∪y) := by ext; simp
    have v1 : x∩insert i y = x∩y := by
      ext j
      by_cases hj : j=i
      · simp [hj,n]
      · simp [hj]
    have v2 : insert i x∩y = x∩y := by
      ext j
      by_cases hj : j=i
      · simp [hj,m]
      · simp [hj]
    have v3 : insert i x∩insert i y = insert i (x∩y) := by ext; simp; tauto
    rw [u1,v1] at h01
    rw [u2,v2] at h10
    rw [u3,v3] at h11
    have cr := cross4 _ _ _ _ h01 h10
      (mul_nonneg (pos _).2.2.1 (pos _).2.2.2)
      (mul_nonneg (pos (x∪y)).2.2.1 (pos (insert i (x∩y))).2.2.2) (by
        have z := mul_le_mul h00 h11 (mul_nonneg (pos _).1 (pos _).2.1)
          (mul_nonneg (pos _).2.2.1 (pos _).2.2.2)
        linarith only [z])
    linarith only [h00,h11,cr]

def Lattice (w : Finset I → ℝ) :=
  ∀ x y, w x*w y≤w (x∪y)*w (x∩y)

variable [Fintype I]
def Z (w : Finset I → ℝ) := ∑ x, w x
def moment (w f : Finset I → ℝ) := ∑ x, w x*f x
def mean (w f : Finset I → ℝ) := moment w f / Z w

theorem Zpos {w : Finset I → ℝ} (hw : ∀ x, 0<w x) : 0<Z w :=
  sum_pos (fun x _ => hw x) univ_nonempty

theorem reverse_fkg {w f g : Finset I → ℝ}
    (hw : ∀ x, 0 < w x) (lat : Lattice w)
    (hf : ∀ x, 0≤f x) (hg : ∀ x, 0≤g x)
    (inc : Monotone f) (dec : Antitone g) :
    mean w (fun x => f x*g x) ≤ mean w f*mean w g := by
  have z := four (univ : Finset I) (fun x => w x*(f x*g x)) w
    (fun x => w x*f x) (fun x => w x*g x) (fun x =>
      ⟨mul_nonneg (hw x).le (mul_nonneg (hf _) (hg _)),(hw x).le,
       mul_nonneg (hw x).le (hf _),mul_nonneg (hw x).le (hg _)⟩) (by
      intro x _ y _
      have v := mul_le_mul (inc (show x≤x∪y from subset_union_left _ _))
        (dec (show x∩y≤x from inter_subset_left _ _)) (hg _) (hf _)
      have b := mul_le_mul (lat x y) v (mul_nonneg (hf _) (hg _))
        (mul_nonneg (hw _).le (hw _).le)
      dsimp only
      linarith only [b])
  have zu : (univ : Finset I).powerset = univ := by ext; simp
  rw [zu] at z
  have zp := Zpos hw
  unfold mean
  rw [←mul_div_mul_comm,div_le_div_iff zp (mul_pos zp zp)]
  have e : moment w (fun x => f x*g x)*Z w ≤ moment w f*moment w g := z
  linarith only [mul_le_mul_of_nonneg_right e zp.le]

#print axioms four
#print axioms reverse_fkg
end Fold152
