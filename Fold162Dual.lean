import Fold162Expand
open Finset Tile148 Classical Fold160 Fold161
open scoped BigOperators symmDiff
noncomputable section
namespace Fold162
variable {n : ℕ}
local notation "Kset" => Finset (Key n)

theorem check_all (W S : Kset) :
    (∃ T ⊆ W,even read (S ∆ T)) ↔ ∀ x ∈ fixed W,mono read S x=1 := by
  constructor
  · rintro ⟨T,h,g⟩ x hx
    have r : mono read T x=1 := prod_eq_one (fun e he => (mem_filter.mp hx).2 e (h he))
    have d := g x
    rw [xor_mono,r,mul_one] at d
    exact d
  intro h
  by_contra z
  push_neg at z
  have a : (∑ T ∈ W.powerset,∑ x,mono read (S ∆ T) x) = 0 := by
    apply sum_eq_zero
    intro T ht
    rw [orthogonal read read_lin,if_neg (z T (mem_powerset.mp ht))]
  rw [sum_comm] at a
  simp only [xor_mono,←mul_sum,selector] at a
  have u (x : Config (Node n)) :
      mono read S x * (if ∀ e ∈ W,read e x=1 then (2:ℝ)^W.card else 0) =
        if ∀ e ∈ W,read e x=1 then (2:ℝ)^W.card else 0 := by
    split
    · rename_i b
      rw [h x (mem_filter.mpr ⟨mem_univ _,b⟩),one_mul]
    · rw [mul_zero]
  simp only [u,←sum_filter,sum_const,nsmul_eq_mul] at a
  have f : (fixed W).Nonempty := by
    refine ⟨fun _ => false,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rintro ⟨v,_|i⟩ _ <;> simp [Fold160.read,spin]
  have m : 0 < (fixed W).card := card_pos.mpr f
  change ((fixed W).card:ℝ)*2^W.card=0 at a
  exact (show (0:ℝ)<(fixed W).card*2^W.card by positivity).ne' a

def forcedOn (p : ArrayC n) : Kset := univ.filter (fun e => (p e).1=0)
def both (p : ArrayC n) : Kset := univ.filter (fun e => (p e).1≠0 ∧ (p e).2≠0)
def intact (p : ArrayC n) := ∀ e,p e≠(0,0)

theorem forced_valid {p : ArrayC n} (a : intact p) : works p (forcedOn p) := by
  intro e
  rw [coeff]
  simp only [forcedOn,mem_filter,mem_univ,true_and]
  split
  · rename_i h
    exact fun q => a e (Prod.ext h q)
  · assumption

theorem difference {p : ArrayC n} {U V : Kset} (h : works p U) (g : works p V) :
    U ∆ V ⊆ both p := by
  intro e w
  specialize h e
  specialize g e
  rcases mem_symmDiff.mp w with ⟨i,j⟩|⟨i,j⟩ <;>
    simp [both,coeff,i,j] at h g ⊢ <;> exact ⟨by assumption,by assumption⟩

theorem change_set {p : ArrayC n} {U V : Kset} (h : works p U) (g : V ⊆ both p) :
    works p (U ∆ V) := by
  intro e
  by_cases j : e∈V
  · have m := (mem_filter.mp (g j)).2
    rw [coeff]
    split
    · exact m.2
    · exact m.1
  · simpa only [coeff,mem_symmDiff,j,not_false_eq_true,and_true,false_and,or_false] using h e

theorem criterion {p : ArrayC n} (h : positive p) (a : intact p) :
    0 < Z p ↔ ∀ x ∈ fixed (both p),mono read (forcedOn p) x=1 := by
  rw [strict h,←check_all]
  constructor
  · rintro ⟨S,i,j⟩
    exact ⟨_,difference (forced_valid a) j,by rw [symmDiff_symmDiff_cancel_left];exact i⟩
  · rintro ⟨S,i,j⟩
    exact ⟨_,j,change_set (forced_valid a) i⟩

#print axioms check_all
#print axioms criterion
end Fold162
