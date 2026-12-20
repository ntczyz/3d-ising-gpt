import PrefixRev229Group

open Cubic Filter Topology Real Set
noncomputable section
namespace Rev229

variable {N r R : ℕ} [NeZero N] {K h z : ℝ}

theorem finiteMagOrder (N : ℕ) [NeZero N] (K : ℝ) : Monotone (torusMag N K) := by
  intro a b hab
  rcases hab.eq_or_lt with e | s
  · rw [e]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr s)
  linarith only [torusMag_tangent N K a b,torusMag_tangent N K b a]

theorem integrateGroup (hK : 0 < K) (hh : 0 < h) (hr : R ≤ r)
    (hN : 2*r+1 < N) (a : Holds K z r R) :
    h * (R:ℝ)^3 * (z-(torusMag N K h)^2) ≤ 2 * torusMag N K h := by
  let T := (R:ℝ)^3 * (z-(torusMag N K h)^2)
  let F := fun t => torusMag N K t - t*T
  have d (t : ℝ) : HasDerivAt F (deriv (torusMag N K) t - T) t := by
    have v := ((ABF.mag_field N K t).hasDerivAt).sub ((hasDerivAt_id' t).mul_const T)
    rw [one_mul] at v
    exact v
  have hh2 : 0 < h/2 := by positivity
  have hl : h/2 ≤ h := by linarith
  have mon : MonotoneOn F (Icc (h/2) h) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt)
    intro t ht
    have c : t ∈ Icc (h/2) h := interior_subset ht
    have p := hh2.trans_le c.1
    have q := pow_le_pow_left₀ (ABF.mag_pos N hK.le p).le (finiteMagOrder N K c.2) 2
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (sub_le_sub le_rfl q)
      (pow_nonneg (Nat.cast_nonneg (α:=ℝ) R) 3)).trans (clusterDerivative hK p hr hN a))
  have g := mon ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl
  dsimp [F,T] at g
  linarith only [g,ABF.mag_pos N hK.le hh2]

theorem secantGroup (hK : 0 < K) (hh : 0 < h) (hr : R ≤ r)
    (hN : 2*r+1 < N) (a : Holds K z r R) {b : ℝ} (hb : 0 < b) :
    h * (R:ℝ)^3 * (z-(ABF.secN N K h b)^2) ≤ 2 * ABF.secN N K h b := by
  have p := ABF.lowM N K h hb
  have q := pow_le_pow_left₀ (ABF.mag_pos N hK.le hh).le p 2
  refine le_trans ?_ ((integrateGroup hK hh hr hN a).trans (mul_le_mul_of_nonneg_left p
    (by norm_num : (0:ℝ) ≤ 2)))
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl q) (by positivity)

#print axioms finiteMagOrder
#print axioms integrateGroup
#print axioms secantGroup

end Rev229
