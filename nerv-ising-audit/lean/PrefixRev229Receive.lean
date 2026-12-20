import IsingPort.Identify
import IsingPort.Uniqueness
import Plus
import Columns
open IsingPort Cubic Cubic.Plus Filter Topology
noncomputable section
namespace Rev229

theorem centerToPlus {F : Line} (f : F.Laws) (e : Reading F) (r : ℕ) :
    e.map (F.average r F.critical true (fun σ => F.spin true σ origin)) = central onset 0 r := by
  rw [e.center f,e.critical f,central_zero]
  rw [← criticalBeta_eq_onset]

theorem criticalPinNN (r : ℕ) : 0 ≤ central onset 0 r := by
  have p := ColumnAudit.onset_pos.le
  have h : 0 ≤ spontaneous onset := by
    apply ge_of_tendsto (secant_limit p)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (secant_pos p hx).le
  exact h.trans (spontaneous_le_center p r)

theorem centerReading {F : Line} (f : F.Laws) (h :
    ∃ C H : F.R, ∀ r : Nat, F.le F.o (F.natural (r+1)) → ∃ m j : F.R,
      F.le (F.average r F.critical true (fun σ => F.spin true σ origin)) (F.mul C m) ∧
      F.le (F.natural (r+1)) j ∧ F.le (F.mul j (F.mul m m)) H) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, ((r:ℝ)+1) * central onset 0 r ^ 2 ≤ D := by
  obtain ⟨e⟩ := readable F f
  obtain ⟨C,H,g⟩ := h
  refine ⟨|e.map C ^ 2 * e.map H|+1, by positivity, ?_⟩
  intro r
  have h1 : F.le F.o (F.natural (r+1)) := by
    rw [e.le,e.natural,e.one]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  obtain ⟨m,j,u,v,w⟩ := g r h1
  rw [e.le,centerToPlus f e,e.mul] at u
  rw [e.le,e.natural] at v
  push_cast at v
  rw [e.le,e.mul,e.mul] at w
  have a := pow_le_pow_left₀ (criticalPinNN r) u 2
  have p := mul_le_mul_of_nonneg_left a (show 0 ≤ (r:ℝ)+1 by positivity)
  have t := mul_le_mul_of_nonneg_right v (sq_nonneg (e.map m))
  rw [sq] at t
  have z := mul_le_mul_of_nonneg_left (t.trans w) (sq_nonneg (e.map C))
  linarith only [p,z,le_abs_self (e.map C ^ 2 * e.map H)]

#print axioms centerToPlus
#print axioms criticalPinNN
#print axioms centerReading

end Rev229
