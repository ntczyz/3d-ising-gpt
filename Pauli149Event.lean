import Pauli149Law
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem flip_sum (F : Config I) (f : Config I → ℝ) :
    (∑ x, f (Tile148.flip F x)) = ∑ x, f x := by
  let e : Equiv (Config I) (Config I) :=
    ⟨Tile148.flip F, Tile148.flip F, flip_twice F, flip_twice F⟩
  exact Equiv.sum_comp e f

theorem force (B : Finset I) (x z : Config I) :
    ∃ G ∈ B.powerset, ∀ i ∈ B, Tile148.flip (mask G) x i = z i := by
  refine ⟨B.filter (fun i => x i ≠ z i), mem_powerset.mpr (filter_subset _ _), ?_⟩
  intro i hi
  cases a : x i <;> cases b : z i <;> simp [Tile148.flip,mask,hi,a,b]

theorem event_lower (B : Finset I) (z : Config I) (ρ : ℝ) (_hρ : 0<ρ)
    (mass value : Config I → ℝ) (limit : ℝ)
    (pos : ∀ x, 0 ≤ mass x) (total : (∑ x, mass x)=1)
    (bound : ∀ G ∈ B.powerset, ∀ x, ρ^B.card * mass x ≤ mass (Tile148.flip (mask G) x))
    (forced : ∀ x, (∀ i ∈ B, x i=z i) → limit^2 ≤ value x ^ 2) :
    (ρ/2)^B.card * limit^2 ≤ ∑ x, mass x * value x ^ 2 := by
  let f (x : Config I) := mass x * value x ^ 2
  have point (x : Config I) :
      ρ^B.card * mass x * limit^2 ≤ ∑ G ∈ B.powerset, f (Tile148.flip (mask G) x) := by
    obtain ⟨G,hG,ok⟩ := force B x z
    refine le_trans (mul_le_mul (bound G hG x) (forced _ ok) (sq_nonneg _) (pos _)) ?_
    exact single_le_sum (f:=fun H => f (Tile148.flip (mask H) x))
      (fun H _ => mul_nonneg (pos _) (sq_nonneg _)) hG
  have all := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [←sum_mul, ←mul_sum, total, mul_one, sum_comm] at all
  simp_rw [flip_sum] at all
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at all
  rw [div_pow,div_mul_eq_mul_div,div_le_iff (by positivity : (0:ℝ)<2^B.card), mul_comm _ (2^B.card)]
  exact all

theorem seed_color (S B : Finset I) (x z : Config I) (h : S ⊆ B)
    (onB : ∀ i ∈ B, x i=z i) : chi S x = chi S z := by
  exact prod_congr rfl (fun i hi => congrArg spin (onB i (h hi)))

theorem force_color (E : Finset (I × I)) (x z : Config I) (B : Finset I)
    (hz : board E z B) (onB : ∀ i ∈ B, x i=z i) : board E x B := by
  intro e he ha hb
  rw [pair, onB _ ha, onB _ hb]
  exact hz e he ha hb

def cost (t : ℝ) := ratio t ^ 6 / 2

theorem cost_range (t : ℝ) (ht : 0<t) (lt : t<1) :
    0 < cost t ∧ cost t ≤ 1 := by
  obtain ⟨hp,hu⟩ := ratio_pos _ ht lt
  unfold cost
  exact ⟨by positivity,by linarith [pow_le_one 6 hp.le hu]⟩

theorem law_lower (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (η : Config I → ℝ) (α : ℝ) (hα : 0<α) (hη : ∀ x, 0<η x)
    (eig : eigen t E η α) (deg : boundedCut E) (total : (∑ x, law t E η x)=1)
    (n : ℕ) (B : Finset I) (size : B.card ≤ n)
    (z : Config I) (value : Config I → ℝ) (limit : ℝ)
    (forced : ∀ x, (∀ i ∈ B, x i=z i) → limit^2 ≤ value x ^ 2) :
    cost t ^ n * limit^2 ≤ ∑ x, law t E η x * value x ^ 2 := by
  obtain ⟨hp,hu⟩ := cost_range _ ht lt
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le hu size) (sq_nonneg _)) ?_
  refine event_lower B z _ (pow_pos (ratio_pos _ ht lt).1 _) _ _ _
    (fun x => mul_nonneg (plane_pos _ ht lt E x).le (sq_nonneg _)) total ?_ forced
  intro G hg x
  exact law_ratio _ ht lt _ _ _ hα hη eig deg _ _ _
    (by rw [mark_mask]; exact card_le_card (mem_powerset.mp hg))

#print axioms flip_sum
#print axioms event_lower
#print axioms law_lower
end
end Pauli149
