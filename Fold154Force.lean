import Fold154Switch
open Finset
open scoped BigOperators
noncomputable section
namespace Fold154
variable {I : Type*} [DecidableEq I]
local notation "S" => Finset I

def score (t : ℝ) (x y F : S) (f : S → ℝ) := ∑ o∈F.powerset,wt t x y F o*f o

theorem wt_other (t : ℝ) (x y F o : S) {i : I} (hi : i∉F) :
    wt t x (flip {i} y) F o=wt t x y F o := by
  apply prod_congr rfl
  intro j hj
  have e : j∉({i} : S) := by
    simp only [mem_singleton]
    exact fun h => hi (h ▸ hj)
  rw [state_fix _ e]

theorem force_at {t : ℝ} (p : 0<t) (q : t≤1) (x y F : S)
    (f : S → ℝ) (nf : ∀ o,0≤f o) (mf : Monotone f)
    {i : I} (hi : i∈F) :
    t*score t x y F f ≤ score t x (flip {i} y) F f := by
  have n : i∉F.erase i := not_mem_erase _ _
  have h : F=insert i (F.erase i) := (insert_erase hi).symm
  unfold score
  rw [h,marginal n,marginal n,mul_sum]
  apply sum_le_sum
  intro o ho
  have e : i∉o := fun d => n (mem_powerset.mp ho d)
  simp only [wt_insert _ _ _ _ _ n,wt_ignore _ _ _ _ _ n,wt_other _ _ _ _ _ n,
    state_flip _ (mem_singleton_self i), show state o i=false by simp [state,e],
    show state (insert i o) i=true by simp [state]]
  have po := wt_pos p q x y (F.erase i) o
  have s := mul_le_mul_of_nonneg_left (mf (show o≤insert i o from subset_insert _ _))
    (mul_nonneg (edge_pos p q (state x i) (state y i) false) po)
  have c := mul_le_mul_of_nonneg_right (force_one p q (state x i) (state y i))
    (mul_nonneg po (nf (insert i o)))
  have u := mul_nonneg (mul_nonneg (edge_pos p q (state x i) (!(state y i)) false) po) (nf o)
  linarith only [c,u,mul_le_mul_of_nonneg_left s p.le]

theorem flip_insert {P : S} {i : I} (hi : i∉P) (y : S) :
    flip (insert i P) y=flip {i} (flip P y) := by
  ext j
  by_cases e : j=i
  · subst j
    by_cases d : i∈y <;> simp [flip,d,hi]
  by_cases a : j∈P <;> by_cases b : j∈y <;> simp [flip,e,a,b]

theorem force_path {t : ℝ} (p : 0<t) (q : t≤1) (x y F P : S)
    (f : S → ℝ) (nf : ∀ o,0≤f o) (mf : Monotone f)
    (h : P⊆F) :
    t^P.card*score t x y F f ≤ score t x (flip P y) F f := by
  induction P using Finset.induction_on with
  | empty => simp [flip]
  | @insert i P hi ih =>
    have s : P⊆F := (subset_insert i _).trans h
    rw [card_insert_of_not_mem hi,pow_succ',mul_assoc,flip_insert hi]
    exact le_trans (mul_le_mul_of_nonneg_left (ih s) p.le)
      (force_at p q _ _ _ f nf mf (h (mem_insert_self i P)))

#print axioms force_at
#print axioms force_path
end Fold154
