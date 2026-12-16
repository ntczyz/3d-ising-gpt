import Good199
import Mathlib.Algebra.BigOperators.Ring

namespace Site200
open Series199 PowerSeries Finset
open scoped BigOperators
noncomputable section

/-- The finite-volume rooted Lee-Yang input. At an ordinary site the mass is 1. -/
def Spectral (w m : S) : Prop :=
  ∃ A : S, m=w*A ∧ coeff ℝ 0 A=1 ∧
    ∀ n, coeff ℝ (n+1) A≤coeff ℝ n A

theorem spectrum {I : Type*} (E : Finset I) (p r : I → ℝ)
    (hp : ∀ i ∈ E,0≤p i) (mass : ∑ i ∈ E,p i=1)
    (hr : ∀ i ∈ E,0≤r i ∧ r i≤1)
    {w m A : S} (hm : m=w*A)
    (rep : ∀ n,coeff ℝ n A=∑ i ∈ E,p i*(r i)^n) : Spectral w m := by
  refine ⟨A,hm,by simpa [rep] using mass,?_⟩
  intro n
  rw [rep,rep]
  apply sum_le_sum
  intro i hi
  obtain ⟨a,b⟩ := hr i hi
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg a _) b) (hp i hi)

theorem site {w m : S} (hw : w^2=1-X) (hm : Spectral w m) : Good (1-w*m) := by
  obtain ⟨A,rfl,a,b⟩ := hm
  rw [←mul_assoc,←sq,hw,sub_mul,one_mul,show 1-(A-X*A)=1+X*A-A by ring]
  have a0 : constantCoeff ℝ A=1 := by simpa using a
  constructor
  · intro n
    cases n with
    | zero => simp [a0]
    | succ n =>
      rw [map_sub,map_add,coeff_one,coeff_succ_X_mul,if_neg (Nat.succ_ne_zero n)]
      simpa using sub_nonneg.mpr (b n)
  · simp [a0]

#print axioms spectrum
#print axioms site
end
end Site200
