import Charge203
import Gain203
namespace Translate203
open Ferro198 Average203 Finset
open scoped BigOperators
noncomputable section

def cost : ℕ → ℝ
  | 0 => 0
  | n+1 => 1+17*cost n

theorem cost_nonneg (n : ℕ) : 0≤cost n := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [cost];linarith

theorem cost_grow {n m : ℕ} (h : n≤m) : cost n≤cost m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [cost]
    linarith [cost_nonneg m]

theorem price_image {α β : Type*} (t : ℝ) (f : β → ℝ) (r : α → β) (L : List α) :
    price t f (L.map r) = price t (fun a => f (r a)) L := by
  induction L with
  | nil => rfl
  | cons c L ih => rw [List.map_cons,price,ih,price]

variable {I : Type*} [Fintype I] [DecidableEq I] [AddGroup I]
abbrev Edge (I : Type*) := I × Fin 3
def move (i : I) (e : Edge I) : Edge I := (i+e.1,e.2)

theorem shift_sum (S : Finset I) (q : Edge I) (f : Edge I → ℝ) (h : ∀ e,0≤f e) :
    ∑ i ∈ S,f (move i q) ≤ ∑ e,f e := by
  have inj : Function.Injective (fun i => move i q) := by
    intro i j e
    exact add_right_cancel (congrArg Prod.fst e)
  rw [←sum_image (f:=f) (g:=fun i => move i q) (s:=S) (fun _ _ _ _ e => inj e)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h i)

theorem tariff (S : Finset I) (L : List (Edge I)) (t : ℝ)
    (ht : 0<t) (hi : t⁻¹≤17) (f : Edge I → ℝ) (h : ∀ e,0≤f e) :
    ∑ i ∈ S, price t f (L.map (move i)) ≤ cost L.length * ∑ e,f e := by
  induction L with
  | nil => simp [price,cost]
  | cons q L ih =>
    simp only [List.length_cons,cost,List.map_cons,price,sum_add_distrib,←mul_sum]
    have v := mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr ht.le)
    have p : 0≤cost L.length * ∑ e,f e :=
      mul_nonneg (cost_nonneg _) (sum_nonneg fun i _ => h i)
    linarith only [shift_sum S q f h,v,mul_le_mul_of_nonneg_right hi p]

theorem total_eq (S : List I) (hs : S.Nodup) (f : I → F I) (b : Finset I) :
    total S f b=∑ i ∈ S.toFinset,f i b := by
  induction S with
  | nil => simp [total]
  | cons i S ih =>
    have h := List.nodup_cons.mp hs
    rw [total,List.toFinset_cons,sum_insert (by simpa using h.1),ih h.2]

theorem bill (S : List I) (hs : S.Nodup) (r : I → F I) (b : Finset I)
    (L : List (Edge I)) (m : ℕ) (hm : L.length≤m) (t : ℝ)
    (ht : 0<t) (hi : t⁻¹≤17) (f : Edge I → ℝ) (h : ∀ e,0≤f e)
    (single : ∀ i ∈ S,r i b ≤ price t f (L.map (move i))) :
    total S r b≤cost m * ∑ e,f e := by
  rw [total_eq S hs]
  exact (sum_le_sum (fun i hi' => single i (List.mem_toFinset.mp hi'))).trans
    ((tariff S.toFinset L t ht hi f h).trans
      (mul_le_mul_of_nonneg_right (cost_grow hm) (sum_nonneg (fun i _ => h i))))

#print axioms cost_grow
#print axioms price_image
#print axioms shift_sum
#print axioms tariff
#print axioms bill
end
end Translate203
