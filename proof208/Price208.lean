import Thermal208

namespace Saturate208
open Joint207 Grade194 Cubic206
noncomputable section
variable {K R S A E : Type} [Field K] [Field R] [Algebra K R]
    [Field S] [CommRing A] [Field E] [CharZero E] [Algebra R S]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) R] [Algebra (ZMod 2) S]
    [IsScalarTower (ZMod 2) K R] [IsScalarTower (ZMod 2) R S]
    {T : Tower K R} {L : Link T} {J : Germ E}
variable (M : Bridge L J A S) {r s : ℕ} (h : Equation (thermal J) r)

/-- Round 207's lift, generalized from the grade of the partition
    equation to an arbitrary grade and arbitrary linear cost. -/
def transport (B : Grade ℚ E) (k : ℕ) : Cost R where
  W m := {x | ∃ a : A, M.red a = algebraMap R S x ∧ M.emb a ∈ B.atN (m*k)}
  mono := by
    intro i j h x hx
    obtain ⟨a,ha,hb⟩ := hx
    exact ⟨a,ha,B.mono (Nat.mul_le_mul_right _ h) hb⟩
  zero := by
    intro n
    exact ⟨0,by simp,by rw [map_zero];exact (B.atN _).zero_mem⟩
  one := by
    exact ⟨1,by simp,by rw [map_one];exact B.one _⟩
  add := by
    intro n a b ha hb
    obtain ⟨x,hx,hx'⟩ := ha
    obtain ⟨y,hy,hy'⟩ := hb
    exact ⟨x+y,by rw [map_add,hx,hy,map_add],by rw [map_add];exact (B.atN _).add_mem hx' hy'⟩
  mul := by
    intro n m a b ha hb
    obtain ⟨x,hx,hx'⟩ := ha
    obtain ⟨y,hy,hy'⟩ := hb
    exact ⟨x*y,by rw [map_mul,hx,hy,map_mul],by rw [map_mul,Nat.add_mul];exact B.mul hx' hy'⟩

theorem transport_word {m : ℕ} {x : R} (hx : x ∈ L.G.W m) :
    ∃ a : A, M.red a = algebraMap R S x ∧ M.emb a ∈ h.B.atN (m*(2*r+3)) := by
  let B := transport M h.B (2*r+3)
  have hz : L.z ∈ B.W 1 := by
    refine ⟨M.coord,M.rz,?_⟩
    rw [M.ez]
    exact h.B.mono (by omega : 1 ≤ 1*(2*r+3)) h.z1
  have hj (i) : L.g i ∈ B.W i := by
    refine ⟨M.jet i,M.ra i,?_⟩
    rw [M.ea]
    exact old_cost h i
  exact hx B hz hj

/-- The extra dimension is now s arbitrary independent residues.
    They can have large but fixed costs. They need not be powers of
    one transcendental element. -/
theorem fixed_price (n : ℕ) (v : Fin s → A)
    (hv : ∀ i, M.emb (v i) ∈ h.B.atN (D n))
    (lin : LinearIndependent R (fun i => M.red (v i))) :
    s*(4*D n^3) ≤ ((r+1)^2*(Bridge.cost r*D n)+1)^3*r^2 := by
  classical
  obtain ⟨a,ha,hw⟩ := L.lower binary T.powers_free n
  let e := (Fintype.equivFin (Tower.Grid n)).symm
  choose b hb he using fun i => transport_word M h (hw (e i))
  let x := fun i : Fin s × Fin (Fintype.card (Tower.Grid n)) => b i.2 * v i.1
  have li : LinearIndependent (ZMod 2) (fun i => M.red (x i)) := by
    simpa only [x,Function.comp_apply,map_mul,hb] using
      grid_independent (ha.comp e e.injective) lin
  have hq := integral_lift M.emb M.inj M.red x li
  have hb' (i) : M.emb (x i) ∈ h.B.atN (Bridge.cost r * D n) := by
    dsimp only [x]
    rw [map_mul,show Bridge.cost r * D n =
      (22500 * D n)*(2*r+3) + D n by unfold Bridge.cost; ring]
    exact h.B.mul (he i.2) (hv i.1)
  have cap := Output194.rank_cap (Tower194.growth h.gates (Bridge.cost r*D n))
    (fun i => M.emb (x i)) hb' hq
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Tower.grid_card] at cap
  exact cap

#print axioms transport_word
#print axioms fixed_price
end
end Saturate208
