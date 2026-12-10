import SeamChain134
import SeamTail134
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

namespace DoubleBridge136
open scoped BigOperators
open PowerSeries Matrix

section Formal
variable {R : Type*} [CommRing R]

/-- Second coefficient of a normalized end observable when Z*f=N. The
normalization cancels the disconnected part of both N₂ and the first return. -/
theorem end_response (Z f N : PowerSeries R) (c S P m₁ m₂ : R)
    (eqn : Z*f=N) (z0 : coeff R 0 Z=1) (z1 : coeff R 1 Z=S)
    (z2 : coeff R 2 Z=P) (c0 : coeff R 0 f=c)
    (n1 : coeff R 1 N=m₁) (n2 : coeff R 2 N=m₂) :
    coeff R 2 f=(m₂-c*P)-S*(m₁-c*S) := by
  have e1 := congrArg (coeff R 1) eqn
  have e2 := congrArg (coeff R 2) eqn
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e1 e2
  simp [Finset.sum_range_succ,z0,z1,z2,c0,n1,n2] at e1 e2
  have first : coeff R 1 f=m₁-c*S := by linear_combination e1
  rw [first] at e2
  linear_combination e2

variable {I : Type*} [Fintype I] [DecidableEq I]
def ob (l r : I → R) : Matrix I I R →+ R where
  toFun M := l ⬝ᵥ (M *ᵥ r)
  map_zero' := by simp
  map_add' := by simp [Matrix.add_mulVec,dotProduct_add]

private theorem rankcut (l r c : I → R) (X Y : Matrix I I R) :
    ob l r (X * vecMulVec c c * Y) = ob l c X * ob c r Y := by
  have cut (v : I → R) : vecMulVec c c *ᵥ v = (c ⬝ᵥ v) • c := by
    funext i
    change (∑ k,(c i*c k)*v k) = (∑ k,c k*v k)*c i
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)
  simp only [ob,AddMonoidHom.coe_mk,ZeroHom.coe_mk,←mulVec_mulVec,
    cut,mulVec_smul,dotProduct_smul,smul_eq_mul]
  exact mul_comm _ _

/-- In a marked interval every cut replaces one raw moment matrix by ccᵀ.
The two end measures may be different and carry independent formal variables.
n+1 is the number of singly marked interfaces between the ends. -/
theorem bridge_renewal (M : Matrix I I R) (c l r : I → R) (n : ℕ) :
    let G := M-vecMulVec c c
    ob l r (M^n) = ob l r (G^n) +
      ∑ i ∈ Finset.range n, ob l c (G^i) * ob c r (M^(n-1-i)) := by
  dsimp only
  let G := M-vecMulVec c c
  change ob l r (M^n) = ob l r (G^n) + _
  have h := congrArg (ob l r) (SeamChain134.telescoping M G n)
  rw [map_sub,map_sum] at h
  have eq : M-G=vecMulVec c c := sub_sub_cancel _ _
  simp only [eq,rankcut] at h
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp h
end Formal

section Positive
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The end response may have either sign; covariance positive
semidefiniteness still makes every two-end bridge coefficient nonnegative. -/
theorem bridge_nonneg (G : Matrix I I ℝ) (sym : G.transpose=G)
    (psd : ∀ v, 0≤v ⬝ᵥ (G *ᵥ v)) (n : ℕ) (b : I → ℝ) :
    0≤ b ⬝ᵥ ((G^n) *ᵥ b) := by
  suffices all : ∀ v, 0≤ v ⬝ᵥ ((G^n) *ᵥ v) from all b
  induction n using Nat.twoStepInduction with
  | H1 => intro v; simp only [pow_zero,one_mulVec,dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  | H2 => intro v; simpa using psd v
  | H3 n ih _ =>
    intro v
    have p : G^(n+2) = G*(G^n*G) := by rw [←pow_succ,pow_succ']
    rw [p,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,sym,←mulVec_mulVec]
    exact ih (G *ᵥ v)

/-- For a one-plane law μ, take Y(σ,p)=√μ(σ)·(χ_p(σ)-c_p).
Then G=YᵀY is precisely its centered covariance matrix. -/
theorem gram_bridge {S : Type*} [Fintype S] (Y : Matrix S I ℝ) (n : ℕ) (b : I → ℝ) :
    0 ≤ b ⬝ᵥ (((Y.transpose*Y)^n) *ᵥ b) := by
  apply bridge_nonneg _ (by simp) _ n b
  intro v
  rw [←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,transpose_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem bridge_upper (G : Matrix I I ℝ) (sym : G.transpose=G) (χ : ℝ)
    (pos : ∀ i j,0≤G i j) (row : ∀ i,∑ j,G i j ≤ χ^2) (n : ℕ) (b : I → ℝ) :
    b ⬝ᵥ ((G^n) *ᵥ b) ≤ (∑ i,b i^2)*χ^(2*n) := by
  obtain ⟨p,h⟩ := SeamTail134.power_rows G (χ^2) (sq_nonneg _) pos row n
  rw [pow_mul]
  exact SeamTail134.quadratic_upper _ _ (by rw [transpose_pow,sym]) p h b
end Positive
#print axioms end_response
#print axioms bridge_renewal
#print axioms bridge_nonneg
#print axioms gram_bridge
#print axioms bridge_upper
end DoubleBridge136
