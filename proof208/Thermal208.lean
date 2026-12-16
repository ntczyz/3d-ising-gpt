import Jets207
import Mathlib.Algebra.Algebra.Subalgebra.Basic

namespace Saturate208
open Joint207 Grade194
noncomputable section
variable {E : Type} [Field E] [CharZero E]

def energy (J : Germ E) := J.v / J.G

/-- The auxiliary germ records only the three ordinary energy jets.
    Its own normalized derivatives play no role in the proof. -/
def thermal (J : Germ E) : Germ E where
  f := J.f
  z := J.z
  G := energy J
  v := J.f.d (energy J)
  q := J.f.d (J.f.d (energy J))
  dz := J.dz
  dG := rfl
  dv := rfl
  a := Nat.rec 1 (fun i a => ((i:ℚ)+1)⁻¹ •
    (J.f.d a + (J.f.d (energy J)/energy J)*a))
  init := rfl
  step := fun _ => rfl

variable {J : Germ E} {r : ℕ}
def Dep2 (J : Germ E) := Dep (thermal J).inputs (thermal J).q

theorem energy_cap (h : Dep2 J) (hg : energy J ≠ 0) :
    ∃ r, Nonempty (Equation (thermal J) r) := by
  obtain ⟨_,p,hp⟩ := Rel.separable h
  exact ⟨_,⟨(thermal J).model p hp hg⟩⟩

variable (h : Equation (thermal J) r)

/-- Controlling the original G-normalized generators, with H but
    without G in the characteristic-zero generators. -/
theorem old_cost (i : ℕ) : J.a i ∈ h.B.atN (i*(2*r+3)) := by
  induction i with
  | zero =>
    rw [J.init]
    exact h.B.one _
  | succ i ih =>
    rw [J.step,Nat.succ_mul]
    apply Submodule.smul_mem
    apply Submodule.add_mem
    · exact h.stable ih
    · rw [mul_comm]
      exact h.B.mul ih (h.B.mono (by omega : 1 ≤ 2*r+3) h.g1)

def unionAlg (B : Grade ℚ E) : Subalgebra ℚ E where
  carrier := {x | ∃ i, x ∈ B.atN i}
  zero_mem' := ⟨0,(B.atN _).zero_mem⟩
  one_mem' := ⟨0,B.one _⟩
  add_mem' := by
    rintro a b ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨max i j,(B.atN _).add_mem (B.mono (le_max_left _ _) hi)
      (B.mono (le_max_right _ _) hj)⟩
  mul_mem' := by
    rintro a b ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i+j,B.mul hi hj⟩
  algebraMap_mem' := by
    intro q
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨0,(B.atN _).smul_mem q (B.one _)⟩

/-- Membership in the least rational algebra containing z and a_j(G).
    This universal property includes all rational polynomial combinations. -/
def Built (J : Germ E) (x : E) := ∀ B : Subalgebra ℚ E,
  J.z ∈ B → (∀ i, J.a i ∈ B) → x ∈ B

theorem in_budget {x : E} (ha : Built J x) : ∃ i, x ∈ h.B.atN i :=
  ha (unionAlg h.B) ⟨1,h.z1⟩ (fun i => ⟨_,old_cost h i⟩)

#print axioms energy_cap
#print axioms old_cost
#print axioms in_budget
end
end Saturate208
