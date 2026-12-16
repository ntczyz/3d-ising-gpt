import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

namespace Plane212

theorem reverse_rotation {ι : Type} [AddCommGroup ι]
    (r s : ι) (h : r+r≠0) (e : ∀ i, -(i+r)+s= -i+s+r) : False := by
  have v := e 0
  simp only [zero_add,neg_zero] at v
  have hx : -r=r := add_left_cancel (show s+ -r=s+r by rwa [add_comm s (-r)])
  exact h (by simpa only [hx] using (show -r+r=0 by abel))

theorem flip_trivial {ι : Type} [AddCommGroup ι] (r i : ι) :
    -(-i+r)+r=i := by abel

theorem short_cycle {N r s : ℕ} (hr : r<N) (hs : s<N)
    (h4 : N ∣ 4*r) (h2 : ¬ N ∣ 2*r) (hs2 : N ∣ 2*s) :
    s=0 ∨ 2*r=s ∨ 2*r=s+N := by
  obtain ⟨u,hu⟩ := h4
  obtain ⟨v,hv⟩ := hs2
  have hu4 : u<4 := by
    by_contra e
    have := Nat.mul_le_mul_left N (show 4≤u by omega)
    omega
  have hv2 : v<2 := by
    by_contra e
    have := Nat.mul_le_mul_left N (show 2≤v by omega)
    omega
  have hne : 2*r≠0 ∧ 2*r≠N := ⟨fun h => h2 ⟨0,by omega⟩,fun h => h2 ⟨1,by omega⟩⟩
  have le : u=0 ∨ u=1 ∨ u=2 ∨ u=3 := by omega
  have ve : v=0 ∨ v=1 := by omega
  rcases le with h|h|h|h <;> subst u <;>
    rcases ve with g|g <;> subst v <;> omega

theorem fixed_odd {x k : ℕ} (hx : x<2*k+1)
    (h : (2*k+1) ∣ 2*x) : x=0 := by
  obtain ⟨v,hv⟩ := h
  have hv2 : v<2 := by
    by_contra e
    have := Nat.mul_le_mul_left (2*k+1) (show 2≤v by omega)
    omega
  rcases (show v=0 ∨ v=1 by omega) with rfl|rfl <;> omega

#print axioms reverse_rotation
#print axioms flip_trivial
#print axioms short_cycle
#print axioms fixed_odd
end Plane212
