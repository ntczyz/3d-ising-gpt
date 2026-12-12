import Modes171Layer
import Gate165Physical
open Gate165 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Modes171

def flux (a b c d : Bool) := xor (xor a b) (xor c d)
def energy (a b c d : Bool) :=
  spin a*spin b+spin b*spin c+spin c*spin d+spin d*spin a

theorem resolve (a b c d : Bool) :
    energy a b c d=if flux a b c d then 0 else
      2*(spin a*spin b+spin a*spin d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [energy,flux,spin]

theorem local_kernel (K : ℝ) (a b c d : Bool) :
    exp (K*energy a b c d) =
      if flux a b c d then 1 else
      cosh (2*K)^2 * ((1+tanh (2*K)*(spin a*spin b))*(1+tanh (2*K)*(spin a*spin d))) := by
  rw [resolve]
  split
  · simp
  · rw [show K*(2*(spin a*spin b+spin a*spin d)) =
         2*K*(spin a*spin b)+2*K*(spin a*spin d) by ring,
        exp_add,physical_edge,physical_edge]
    ring

variable {I : Type} [Fintype I] [LinearOrder I]
def energyT (K : ℝ) (x : State I) := ∏ i,exp (K*spin (x i))

theorem bit_response (K : ℝ) (i : Bool) :
    (∑ b : Bool,spin (i && b)*exp (K*spin b)) =
    if i then 2*sinh K else 2*cosh K := by
  cases i <;> simp [Fintype.sum_bool,spin,cosh_eq,sinh_eq,neg_mul] <;> ring

theorem fourier_edge (K : ℝ) (t : State I) :
    walsh (energyT K) t=∏ i,if t i then 2*sinh K else 2*cosh K := by
  have e (x : State I) :
      chi x t*energyT K x=∏ i,spin (t i && x i)*exp (K*spin (x i)) := by
    rw [chi,sign,occupied,prod_filter,energyT,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    cases t i <;> simp [spin]
  rw [walsh]
  simp only [e,←bit_response]
  rw [prod_univ_sum]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext; simp

#print axioms resolve
#print axioms local_kernel
#print axioms fourier_edge
end Modes171
