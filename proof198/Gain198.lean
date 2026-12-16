import Path198

namespace Ferro198
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {t s : ℝ} {w d : Weight V}

/-- A list of additional interactions with arbitrary nonnegative couplings. -/
inductive Grows (w : Weight V) : Weight V → Prop
  | refl : Grows w w
  | more {d : Weight V} (h : Grows w d) (p : V → ℕ) (s : ℝ)
      (hs : 0≤s) (lt : s<1) : Grows w (bond d s p)

theorem ferro_grows (hw : Ferro w) (g : Grows w d) : Ferro d := by
  induction g with
  | refl => exact hw
  | more _ _ _ h l ih => exact Ferro.add _ _ h l ih

theorem can_grows (g : Grows w d) (b : V → ℕ) (hc : CanCut w t b) : CanCut d t b := by
  induction g with
  | refl => exact hc
  | more _ p s h l ih =>
    obtain ⟨r,hr,eq⟩ := ih
    refine ⟨bond r s p,Ferro.add _ _ h l hr,?_⟩
    rw [eq]
    funext σ
    unfold bond
    ring

theorem gain (hw : Ferro w) (hs : 0≤s) (p a : V → ℕ) :
    mean (bond w s p) a - mean w a = s/(1+s*mean w p)*cov w p a := by
  have hm : Z (bond w s p)=Z w+s*mom w p := by simp only [Z,mstep,zero_add]
  have h := zpos hw
  have hn := positive hw p
  unfold cov mean
  rw [hm,mstep,add_comm a p]
  field_simp
  ring

theorem grows (hw : Ferro w) (g : Grows w d) (a : V → ℕ) : mean w a≤mean d a := by
  induction g with
  | refl => exact le_rfl
  | @more r c p s h _ ih =>
    have hr := ferro_grows hw c
    apply le_trans ih
    rw [←sub_nonneg,gain hr h]
    have hp := (interval hr p).1
    exact mul_nonneg (by positivity) (gks hr _ _)

theorem compare (ht : 0<t) (lt : t<1) (hw : Ferro w)
    (L : List (V → ℕ)) (hd : ∀ b ∈ L, CanCut w t b) (g : Grows w d) :
    mean d L.sum - mean w L.sum ≤ price t (fun b => mean d b - mean w b) L := by
  induction g with
  | refl =>
    have e : (fun b => mean w b - mean w b) = fun b => 0*mean w b := by funext b;ring
    rw [e,price_scale,zero_mul,sub_self]
  | @more r c p s hs _ ih =>
    have hr := ferro_grows hw c
    have hc (b) (hb : b ∈ L) := can_grows c b (hd b hb)
    have split (a : V → ℕ) : mean (bond r s p) a - mean w a =
        s/(1+s*mean r p)*cov r p a + (mean r a-mean w a) := by
      rw [←gain hr hs]; ring
    simp only [split,price_add,price_scale]
    have hp := (interval hr p).1
    exact add_le_add (mul_le_mul_of_nonneg_left (path ht lt hr p L hc) (by positivity)) ih

theorem uniform (ht : 0<t) (lt : t<1) (hw : Ferro w)
    (L : List (V → ℕ)) (hd : ∀ b ∈ L, CanCut w t b) (g : Grows w d)
    (u : ℝ) (eq : ∀ b ∈ L, mean d b - mean w b=u) :
    0≤mean d L.sum - mean w L.sum ∧
    mean d L.sum - mean w L.sum ≤ (∑ i ∈ range L.length,(t⁻¹)^i)*u :=
  ⟨sub_nonneg.mpr (grows hw g _),(compare ht lt hw L hd g).trans_eq (mixed L _ t u eq)⟩

#print axioms ferro_grows
#print axioms can_grows
#print axioms gain
#print axioms grows
#print axioms compare
#print axioms uniform
end
end Ferro198
