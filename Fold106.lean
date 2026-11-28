import LatticeMap105
import Mathlib.Tactic.Ring

namespace Fold106

-- A seam mask is a Boolean occupation on each column. Here o is the
-- required physical source parity and r the boundary of the internal graph.
theorem seam_forced (o r s : Bool) :
    (xor r s = o) ↔ s = xor r o := by cases o <;> cases r <;> cases s <;> decide

-- (A,B) is the ordered pair of internal edge sets. The mirror sends the
-- lower half to the upper and applies the same transverse isometry to both.
theorem fixed_pair {α : Type*} (g : α → α) (a b : α) :
    (a=g b ∧ b=g a) ↔ (g (g a)=a ∧ b=g a) := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by simpa [k] using h.symm,k⟩
  · rintro ⟨h,k⟩
    exact ⟨by simpa [k] using h.symm,k⟩

-- A mirrored internal edge occurs twice, while a seam orbit occurs once.
theorem folded_weight {R : Type*} [CommMonoid R] (u v : R) (i j k : ℕ) :
    u^k*(u^i*v^j)*(u^i*v^j)=u^k*((u^2)^i*(v^2)^j) := by
  rw [←pow_mul, ←pow_mul]
  simp only [two_mul,pow_add]
  ac_rfl

-- Boundary of the central edge set equals the xor of the incident sources
-- of the two halves when the mirror goes through a vertex layer.
theorem central_layer (r gr b : Bool) :
    xor (xor r gr) b = false ↔ b = xor r gr := by
  cases r <;> cases gr <;> cases b <;> decide

-- Two finite differences recover a connected support's exact span
-- from all placements in an interval of n+1 vertices.
def placements (n s : ℤ) := max (n-s+1) 0
theorem exact_span (n s : ℤ) :
    placements n s-2*placements (n-1) s+placements (n-2) s =
    if n=s then 1 else 0 := by
  unfold placements
  split <;> omega

-- Signed Burnside sums of the ordinary and mirror cosets have size 16.
theorem mod_sixteen (c3 c2 c1 mirror orbits : ℤ)
    (h : c3+2*c2+5*c1+mirror=16*orbits) :
    c3-(-2*c2-5*c1-mirror)=16*orbits := by omega

end Fold106
