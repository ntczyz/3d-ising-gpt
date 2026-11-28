import Wick99
namespace OddWick99
open scoped BigOperators
open Wick99
noncomputable section
abbrev Odd (n : ℕ) (α : Type*) := {s : Finset α // s.card=2*n+1}
abbrev Mark (n : ℕ) (α : Type*) := Σ s : Odd n α, ↥s.val
variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
def rest (s : Odd n α) (i : ↥s.val) : Source n α :=
 ⟨s.val.erase i.val, by rw [Finset.card_erase_of_mem i.property,s.property]; omega⟩
def split (u : Mark n α) : α × Source n α := (u.2.val,rest u.1 u.2)
theorem split_injective : Function.Injective (split (α:=α) (n:=n)) := by
 rintro ⟨s,i⟩ ⟨t,j⟩ h
 have ij : i.val=j.val := congrArg Prod.fst h
 have parts : s.val.erase i.val=t.val.erase j.val := congrArg (fun p : α × Source n α => p.2.val) h
 have st : s=t := by
  apply Subtype.ext
  calc
   s.val=insert i.val (s.val.erase i.val) := (Finset.insert_erase i.property).symm
   _=insert j.val (t.val.erase j.val) := by rw [parts,ij]
   _=t.val := Finset.insert_erase j.property
 subst t
 have hj : i=j := Subtype.ext ij
 subst j
 rfl
def ghost (m : α → ℝ) (g : α × α → ℝ) (s : Odd n α) :=
 ∑ i : ↥s.val, m i.val*wick g (rest s i)
theorem local_cauchy (m : α → ℝ) (g : α × α → ℝ) (s : Odd n α) :
 ghost m g s ^2 ≤ ((2*n+1:ℕ):ℝ)*(∑ i : ↥s.val, m i.val^2*(wick g (rest s i))^2) := by
 classical
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥s.val) (fun _ => (1:ℝ))
   (fun i => m i.val*wick g (rest s i))
 simpa [ghost,s.property,mul_pow] using h
theorem drop_disjointness (m : α → ℝ) (f : Source n α → ℝ) :
 (∑ s : Odd n α, ∑ i : ↥s.val, m i.val^2*f (rest s i)^2) ≤
 (∑ i, m i^2)*(∑ t : Source n α, f t^2) := by
 classical
 let e : Mark n α ↪ (α × Source n α) := ⟨split,split_injective⟩
 let w : α × Source n α → ℝ := fun p => m p.1^2*f p.2^2
 rw [Finset.sum_sigma',Finset.univ_sigma_univ]
 change (∑ u : Mark n α, w (e u)) ≤ _
 rw [←Finset.sum_map Finset.univ e w]
 calc
  _ ≤ ∑ p, w p := Finset.sum_le_univ_sum_of_nonneg (fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  _ = _ := by
   rw [Fintype.sum_prod_type]
   simp only [w,←Finset.mul_sum,Finset.sum_mul]
theorem ghost_sharp (m : α → ℝ) (g : α × α → ℝ) :
 (∑ s : Odd n α, ghost m g s^2) ≤
 ((2*n+1:ℕ):ℝ)*(∑ i, m i^2)*(((pairCount n : ℝ)^2/((2*n).factorial : ℝ))*(∑ p, g p^2)^n) := by
 classical
 let c : ℝ := ((2*n+1:ℕ):ℝ)
 have hc : 0≤c := by dsimp [c]; positivity
 calc
  _ ≤ ∑ s : Odd n α, c*(∑ i : ↥s.val, m i.val^2*wick g (rest s i)^2) :=
   Finset.sum_le_sum (fun s _ => local_cauchy m g s)
  _ = c*(∑ s : Odd n α, ∑ i : ↥s.val, m i.val^2*wick g (rest s i)^2) := (Finset.mul_sum ..).symm
  _ ≤ c*((∑ i, m i^2)*(∑ t : Source n α, wick g t^2)) :=
   mul_le_mul_of_nonneg_left (drop_disjointness m (wick g)) hc
  _ ≤ _ := by
   rw [←mul_assoc]
   exact mul_le_mul_of_nonneg_left (wick_sharp g) (mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
theorem ghost_bound (m : α → ℝ) (g : α × α → ℝ) :
 (∑ s : Odd n α, ghost m g s^2) ≤ ((2*n+1:ℕ):ℝ)*(∑ i, m i^2)*(∑ p, g p^2)^n := by
 have h : (pairCount n : ℝ)^2/((2*n).factorial : ℝ) ≤ 1 := by
  apply (div_le_one (by exact_mod_cast Nat.factorial_pos (2*n))).2
  exact_mod_cast square_count n
 apply (ghost_sharp m g).trans
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 exact mul_le_of_le_one_left (by positivity) h
theorem odd_correlations (m : α → ℝ) (g : α × α → ℝ) (c : Odd n α → ℝ)
    (lo : ∀ s, 0≤c s) (hi : ∀ s, c s≤ghost m g s) :
 (∑ s : Odd n α, c s^2) ≤ ((2*n+1:ℕ):ℝ)*(∑ i, m i^2)*(∑ p, g p^2)^n := by
 apply le_trans _ (ghost_bound m g)
 exact Finset.sum_le_sum (fun s _ => pow_le_pow_left (lo s) (hi s) 2)
end
end OddWick99
