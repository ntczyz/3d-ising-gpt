import Split228
import Pair228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def foldCoeff (n:ℕ) (g:ℕ→ℝ) :=
  (((2*n).choose n:ℝ)+2*∑j∈range n,((2*n).choose (n+j+1):ℝ)*g (j+1))/4^n

theorem momentNewton [Nonempty I] (r:I→ℂ) (u:∀i,Complex.normSq (r i)=1) (n:ℕ) :
    mom (fun i=>axis (r i)) n=foldCoeff n (fun j=>(negPower r j).re) := by
  have h : (negPower r 0).re=1 := by
    have l : (Fintype.card I:ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
    simp only [negPower,pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,div_self l,Complex.one_re]
  have g := pairedSum n (fun j=>(negPower r j).re)
  rw [h,mul_one] at g
  rw [foldCoeff,eq_div_iff (by positivity),←g,mom,div_mul_eq_mul_div,
    mul_comm _ ((4:ℝ)^n),mul_sum]
  simp only [fun i=>axisPow _ (u i) n]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro k _
  rw [←mul_sum,mul_div_assoc,negPower,←Complex.ofReal_natCast,Complex.div_ofReal_re,
    Complex.re_sum]

/-- A finite arithmetic definition at every order, using only plus/minus
    configurations and arithmetic. No zeros or infinite-volume data as input. -/
def table (q:ℝ) (n:ℕ) := foldCoeff n (directPower (2*n+3) q)

theorem stableTable (L:ℕ) [NeZero L] (q:ℝ) (h:0≤q) (k:q≤1) (r:Tor L→ℂ)
    (e:torPoly L q=∏i,(X-C (r i))) (u:∀i,Complex.normSq (r i)=1) (n:ℕ) (l:2*n<L) :
    mom (fun i=>axis (r i)) n=table q n := by
  obtain ⟨z,a,b,_,_⟩ := torSplit (2*n+3) q h k (by omega)
  have c := torNewton L (2*n+3) n l (by omega) q r z e a u b
  rw [momentNewton r u n,table,foldCoeff,foldCoeff]
  have g : ∀j∈range n,(negPower r (j+1)).re=directPower (2*n+3) q (j+1) := by
    intro j hj
    rw [directCorrect _ _ z a b,c (j+1) (mem_range.mp hj)]
  congr 3
  exact sum_congr rfl (fun j hj=>by rw [g j hj])

#print axioms momentNewton
#print axioms stableTable

end Audit228
end
