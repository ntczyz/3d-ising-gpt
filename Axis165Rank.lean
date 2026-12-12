import Axis165Graph
open Fold160 Tile148 Finset Classical
open scoped BigOperators symmDiff
noncomputable section
namespace Axis165
variable {V E : Type} [Fintype V] [Fintype E] (a b : E → V × Bool)
abbrev old := cycles (Prod.fst ∘ a) (Prod.fst ∘ b)
def flags := (old a b).image (mono (link a b))

theorem forget {T : Finset E} (h : T ∈ cycles a b) : T ∈ old a b := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro x
  exact (mem_filter.mp h).2 (x ∘ Prod.fst)

theorem fiber {S : Finset E} (s : S ∈ old a b) :
    ((old a b).filter (fun T => mono (link a b) T = mono (link a b) S)).card =
      (cycles a b).card := by
  apply card_bij' (fun T _ => S ∆ T) (fun T _ => S ∆ T)
  · intro T h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x
    rw [parity_xor,(mem_filter.mp h).2,←parity_xor]
    simp [mono]
  · intro T h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro x
      rw [parity_xor,(mem_filter.mp s).2 x,(mem_filter.mp (forget a b h)).2 x,one_mul]
    · funext x
      rw [parity_xor,(mem_filter.mp h).2 x,mul_one]
  all_goals intros; simp

theorem fibers :
    (old a b).card = (flags a b).card * (cycles a b).card := by
  have z := card_eq_sum_card_fiberwise (f:=mono (link a b)) (s:=old a b)
    (t:=flags a b) (fun _ h => mem_image_of_mem _ h)
  rw [z]
  conv_rhs => rw [←smul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro x h
  obtain ⟨S,s,rfl⟩ := mem_image.mp h
  exact fiber a b s

theorem exact_rank :
    (flags a b).card * (colorings a b).card =
      (colorings (Prod.fst ∘ a) (Prod.fst ∘ b)).card * 2^Fintype.card V := by
  have w := count (Prod.fst ∘ a) (Prod.fst ∘ b)
  rw [←show old a b=cycles _ _ from rfl,fibers] at w
  have z := count a b
  rw [Fintype.card_prod,Fintype.card_bool,mul_two,pow_add] at z
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2:ℕ)^Fintype.card E by positivity)
  rw [mul_assoc,←z,←mul_assoc,←mul_assoc,w]
  ring

#print axioms exact_rank
end Axis165
