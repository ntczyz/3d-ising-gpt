import Limit228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

def axis (r : ℂ) := (1+r.re)/2

theorem axisRange (r : ℂ) (e : Complex.normSq r=1) (p : r≠1) : axis r∈Set.Ico 0 1 := by
  have t := Complex.normSq_pos.mpr (sub_ne_zero.mpr p)
  rw [Complex.normSq_apply] at e t
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at t
  constructor
  · unfold axis
    nlinarith only [e,sq_nonneg r.im,sq_nonneg (r.re+1)]
  · unfold axis
    linarith only [t,e]

theorem projected (u : ℝ) (hu : u∈Set.Icc 0 1) (r : ℂ) (g : Complex.normSq r=1) :
    Complex.normSq (↑(fug u)-r)*(1+u)^2=2^2*den (1-u^2) (axis r) := by
  have p : 0<1+u := by linarith only [hu.1]
  rw [Complex.normSq_sub,Complex.normSq_ofReal,g,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.conj_re,axis,den,fug]
  field_simp
  ring

theorem foldedRoots (r : I→ℂ) (Q : ℝ→ℝ) (p : ∀i,Complex.normSq (r i)=1)
    (eq : ∀t:ℝ,(Q t:ℂ)=∏i,(↑t-r i)) : fold (fun i=>axis (r i)) Q := by
  intro u hu
  have g := congrArg Complex.normSq (eq (fug u))
  rw [Complex.normSq_ofReal,map_prod] at g
  have f := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _=>projected u hu (r i) (p i))
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ] at f
  rw [sq,g,pow_mul,pow_mul]
  exact f

#print axioms axisRange
#print axioms projected
#print axioms foldedRoots

end Audit228
end
