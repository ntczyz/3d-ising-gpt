import Pal228
import Pressure228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

/-- The integers of (4.42). The finite definitions use no zero-finding oracle. -/
def entry (n k:ℕ) : ℤ := (pal n).coeff k

theorem intSeries (y:ℝ) (n:ℕ) (h:0<n) :
    fromZ y (pal n) = ∑ k ∈ range (2*n+1),(entry n k:ℝ)*y^k := by
  have a := (pal n).as_sum_range' (2*n+1) (Nat.lt_succ_of_le (palDegree n h))
  conv => lhs; rw [a]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [←C_mul_X_pow_eq_monomial,map_mul,fromZC,map_pow,fromZX,entry]

/-- The summand at positive order n = j+1, written as in (6.1). -/
def item (K h:ℝ) (j:ℕ) :=
  (∑k∈range (2*(j+1)+1),(entry (j+1) k:ℝ)*(exp (-4*K))^k)*
    ((1-exp (-4*K))/(4*cosh h^2))^(j+1)/((j:ℝ)+1)

theorem itemEqual (K h:ℝ) (j:ℕ) :
    item K h j = term (table (exp (-2*K))) (1/cosh h^2) j := by
  have t : exp (-4*K)=(exp (-2*K))^2 := by
    rw [sq,←exp_add]
    congr 1
    ring
  have b : (1-exp (-4*K))/(4*cosh h^2) =
      ((1-exp (-4*K))/4)*(1/cosh h^2) := by ring
  rw [item,←intSeries _ _ (Nat.succ_pos j),b,mul_pow,t,term,palPhysical _ _ (Nat.succ_pos j)]
  simp only [Nat.succ_eq_add_one,div_eq_mul_inv,mul_inv]
  ring

/-- Periodic cubic Ising pressure. All coefficients are finite integer constructions.
    K is the reduced ferromagnetic coupling, h is the signed reduced uniform field. -/
theorem exactSolution (K h:ℝ) (hk:0≤K) :
    Tendsto (fun L:ℕ=>log (cubicZ (L+3) K h)/((L:ℝ)+3)^3) atTop
      (𝓝 (3*K+log (2*cosh h) - ∑' j,item K h j)) ∧
    Summable (fun j=>‖item K h j‖) ∧
    ∀N:ℕ,0<N→0≤(∑'j,item K h j)-(∑j∈range N,item K h j) ∧
      (∑'j,item K h j)-(∑j∈range N,item K h j)≤(1/cosh h^2)^(N+1)/√(N:ℝ) := by
  have a : item K h=term (table (exp (-2*K))) (1/cosh h^2) := funext (itemEqual K h)
  rw [a]
  refine ⟨pressureLimit K h hk,pressureSum K h hk,?_⟩
  have t := tempRange _ hk
  intro N n
  exact tailEstimate _ _ (boundedTable _ t.1 t.2) (waveRange h) N n

#check exactSolution
#print axioms intSeries
#print axioms itemEqual
#print axioms exactSolution

end Audit228
end
