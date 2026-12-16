import Derivation207

namespace Joint207
open Grade194 Reduce194 Tower194
open scoped BigOperators
noncomputable section
variable {E : Type} [Field E] [CharZero E]

/-- G, its first two ordinary derivatives, and normalized Hasse derivatives
    in characteristic zero. The displayed recurrence follows from the product
    rule and holds for all normalized derivatives, including a_0. -/
structure Germ (E : Type) [Field E] [CharZero E] where
  f : Flow E
  z : E
  G : E
  v : E
  q : E
  dz : f.d z = 1
  dG : f.d G = v
  dv : f.d v = q
  a : ℕ → E
  init : a 0 = 1
  step : ∀ i, a (i+1) = ((i:ℚ)+1)⁻¹ • (f.d (a i) + (v/G) * a i)

namespace Germ
def inputs (J : Germ E) := [J.z,J.G,J.v]
def plain (J : Germ E) := base ℚ (J.q :: J.inputs)
end Germ

/-- Normal form of a polynomial differential equation with nonzero
    separant s. Use the common denominator b = s*G. All bounds are
    fixed once the proposed equation is fixed. -/
structure Equation (J : Germ E) (D : ℕ) where
  poly : Gate (base ℚ J.inputs) J.q D
  s : E
  nz : s*J.G ≠ 0
  sep : s ∈ J.plain.atN D
  den : s*J.G ∈ J.plain.atN D
  top : s*J.G*J.f.d J.q ∈ J.plain.atN D

namespace Equation
variable {J : Germ E} {D : ℕ} (H : Equation J D)
def b := H.s*J.G
def B := base ℚ (H.b⁻¹ :: J.q :: J.inputs)

def inverse : Gate J.plain H.b⁻¹ D where
  e := 1
  pos := by decide
  degree := H.poly.pos.trans_le H.poly.degree
  a := H.b
  ne := H.nz
  ca := H.den
  r := fun _ => 1
  cr := fun _ => J.plain.one _
  eq := by simp [mul_inv_cancel (show H.b ≠ 0 from H.nz)]

theorem gates : Circuit ℚ J.inputs D 2 H.B :=
  Circuit.step (Circuit.step Circuit.start H.poly) H.inverse

theorem toB {k : ℕ} {x : E} (hx : x ∈ J.plain.atN k) : x ∈ H.B.atN k :=
  keep hx

theorem bi : H.b⁻¹ ∈ H.B.atN 1 := newest _ _

theorem z1 : J.z ∈ H.B.atN 1 := gen (H.b⁻¹ :: J.q :: J.inputs) ℚ (by simp [Germ.inputs])
theorem g1 : J.G ∈ H.B.atN 1 := gen (H.b⁻¹ :: J.q :: J.inputs) ℚ (by simp [Germ.inputs])
theorem v1 : J.v ∈ H.B.atN 1 := gen (H.b⁻¹ :: J.q :: J.inputs) ℚ (by simp [Germ.inputs])
theorem q1 : J.q ∈ H.B.atN 1 := gen (H.b⁻¹ :: J.q :: J.inputs) ℚ (by simp [Germ.inputs])

theorem top_der : J.f.d J.q ∈ H.B.atN (D+1) := by
  have h := H.B.mul (H.toB H.top) H.bi
  rwa [mul_right_comm,show H.s*J.G = H.b by rfl,mul_inv_cancel (show H.b ≠ 0 from H.nz),
    one_mul] at h

theorem plain_der {n : ℕ} {x : E} (hx : x ∈ J.plain.atN n) :
    J.f.d x ∈ H.B.atN (n+(D+1)) := by
  apply J.f.budget (xs := J.q :: J.inputs) _ _ hx
  · exact fun _ h => H.toB h
  · intro y hy
    simp only [Germ.inputs,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact H.top_der
    · rw [J.dz]; exact H.B.one _
    · rw [J.dG]; exact H.B.mono (by omega : 1 ≤ D+1) H.v1
    · rw [J.dv]; exact H.B.mono (by omega : 1 ≤ D+1) H.q1

theorem inverse_der : J.f.d (H.b⁻¹) ∈ H.B.atN (2*D+3) := by
  rw [J.f.d_inv (show H.b ≠ 0 from H.nz)]
  apply Submodule.neg_mem
  exact H.B.mono (by omega : 1+(D+(D+1)+1) ≤ 2*D+3)
    (H.B.mul H.bi (H.B.mul (H.plain_der H.den) H.bi))

theorem stable {n : ℕ} {x : E} (hx : x ∈ H.B.atN n) :
    J.f.d x ∈ H.B.atN (n+(2*D+3)) := by
  apply J.f.budget (xs := H.b⁻¹ :: J.q :: J.inputs) le_rfl _ hx
  intro y hy
  rcases List.mem_cons.mp hy with e|h
  · rw [e]
    exact H.inverse_der
  · exact H.B.mono (by omega : 1+(D+1) ≤ 2*D+3)
      (H.plain_der (gen _ ℚ h))

theorem quotient : J.v/J.G ∈ H.B.atN (2*D+3) := by
  have hs : H.s ≠ 0 := left_ne_zero_of_mul H.nz
  have hg : J.G ≠ 0 := right_ne_zero_of_mul H.nz
  have h : (J.v*H.s)*H.b⁻¹ = J.v/J.G := by
    unfold b
    rw [mul_inv_rev,div_eq_mul_inv]
    field_simp
    ring
  rw [←h]
  exact H.B.mono (by omega : 1+D+1 ≤ 2*D+3)
    (H.B.mul (H.B.mul H.v1 (H.toB H.sep)) H.bi)

theorem jet (i : ℕ) : J.a i ∈ H.B.atN (i*(2*D+3)) := by
  induction i with
  | zero =>
    rw [J.init]
    exact H.B.one _
  | succ i ih =>
    rw [J.step,Nat.succ_mul]
    apply Submodule.smul_mem
    apply Submodule.add_mem
    · exact H.stable ih
    · rw [mul_comm]
      exact H.B.mul ih H.quotient

#print axioms gates
#print axioms plain_der
#print axioms inverse_der
#print axioms stable
#print axioms quotient
#print axioms jet
end Equation
end
end Joint207
