import Bridge207

namespace Joint207
open Cubic206 Tower194 Output194
noncomputable section

/-- Explicit witness where four independent indices outgrow the three
    freely chosen generators of a fixed two-gate circuit. -/
theorem defeat (r : ℕ) :
    ∃ n, ((r+1)^2 * (Bridge.cost r*D n)+1)^3 * r^2 < 4*D n^4 := by
  let b := (r+1)^2 * Bridge.cost r
  obtain ⟨n,h,_⟩ := dyadic ((b+1)^3*r^2) 1 (by decide)
  rw [one_mul] at h
  have hd := pos n
  have le : (r+1)^2*(Bridge.cost r*D n)+1 ≤ (b+1)*D n := by
    rw [←mul_assoc,add_mul,one_mul]
    exact Nat.add_le_add_left hd _
  refine ⟨n,?_⟩
  calc
    _ ≤ ((b+1)*D n)^3 * r^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)
    _ = (b+1)^3*r^2 * D n^3 := by ring
    _ < D n * D n^3 := Nat.mul_lt_mul_of_pos_right h (pow_pos hd _)
    _ ≤ 4*D n^4 := by nlinarith [Nat.zero_le (D n^4)]

variable {K R S A E : Type} [Field K] [Field R] [Algebra K R]
    [Field S] [CommRing A] [Field E] [CharZero E] [Algebra R S]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) R] [Algebra (ZMod 2) S]
    [IsScalarTower (ZMod 2) K R] [IsScalarTower (ZMod 2) R S]
    {T : Tower K R} {L : Link T} {J : Germ E}

/-- A second-order implicit differential equation with a nonzero
    separant gives contradictory cubic and quartic cardinal bounds. -/
theorem no_equation (M : Bridge L J A S) {r : ℕ} (H : Equation J r) : False := by
  obtain ⟨n,lt⟩ := defeat r
  obtain ⟨x,hx,hb⟩ := M.block H n
  have he := Output194.rank_cap (Tower194.growth H.gates (Bridge.cost r*D n)) x hb hx
  rw [Bridge.block_card] at he
  exact (not_le_of_gt lt) he

#print axioms defeat
#print axioms no_equation
end
end Joint207
