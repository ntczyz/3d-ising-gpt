import ReflectKernel126

namespace Reflect126
open Matrix BigOperators Finset
noncomputable section
/-- The defining two clauses of positive definiteness, written explicitly to
keep the proof independent of the spectral theorem. -/
theorem strict {L : ℕ} {t : ℝ} (ht : 0<t) (h1 : t≤1) (B : Matrix (Spin L) (Spin L) ℝ)
    (sym : B.conjTranspose=B) (psd : ∀ y,0≤form B y) (diag : ∀ s,0<B s s) :
    (mulK (W L t) B).conjTranspose=mulK (W L t) B ∧
    ∀ x : Spin L → ℝ,x≠0 → 0<dotProduct (star x) ((mulK (W L t) B).mulVec x) := by
  constructor
  · ext i j
    change star (W L t j i*B j i)=W L t i j*B i j
    have h := congrFun (congrFun sym i) j
    change star (B j i)=B i j at h
    simp only [star_trivial] at *
    rw [h,symmW L t j i]
  · intro x hx; rw [quad]; exact strict_form ht h1 B psd diag x hx
end
end Reflect126
#print axioms Reflect126.strict