import Mathlib.Tactic.Ring

namespace SlantedTube7
def key (u z : ℤ) := ((u-2*(z/4))%4,z%4)
theorem complete_label (u z u' z' : ℤ) :
    key u z = key u' z' ↔
      ∃ a b : ℤ, u'-u=2*a-2*b ∧ z'-z=4*a+4*b := by
  constructor
  · intro h
    have hu := congrArg Prod.fst h
    have hz := congrArg Prod.snd h
    simp only [key] at hu hz
    refine ⟨z'/4-z/4+((u'-2*(z'/4))/4-(u-2*(z/4))/4),
      -((u'-2*(z'/4))/4-(u-2*(z/4))/4), ?_⟩
    constructor <;> omega
  · rintro ⟨a,b,hu,hz⟩
    unfold key
    apply Prod.ext <;> simp only <;> omega

theorem shortest_wrap (a b : ℤ) (h : a≠0 ∨ b≠0) :
    8 ≤ 2*|2*a-2*b|+|4*a+4*b| := by
  rcases le_total 0 (2*a-2*b) with h₁|h₁ <;>
    rcases le_total 0 (4*a+4*b) with h₂|h₂ <;>
    simp (disch := omega) only [abs_of_nonneg,abs_of_nonpos] <;> omega
end SlantedTube7
