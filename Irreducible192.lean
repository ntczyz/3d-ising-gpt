import Axis192
/-! Fixed-density reconstruction. The five input polynomials in 'row'
are exact-arithmetic outputs, not axioms about the lattice. -/
namespace Irreducible192
open scoped BigOperators
open Finset
noncomputable section

def row (z : ℝ) : ℕ → ℝ
  | 0 => 16
  | 1 => 12*z-240
  | 2 => -168*z+2286
  | 3 => 8*z^2+1696*z-18400
  | 4 => 18*z^2-16044*z+138792
  | _ => 0

def trans (k : ℕ) (w : ℝ) :=
  ∑ i ∈ range 5, ((k+i+5).choose (11+2*i) : ℝ) * row (4+w) i

theorem six (w : ℝ) : trans 6 w=16 := by
  norm_num [trans,sum_range_succ,row,Nat.choose]
theorem seven (w : ℝ) : trans 7 w=12*w := by
  norm_num [trans,sum_range_succ,row,Nat.choose]
  ring
theorem eight (w : ℝ) : trans 8 w=174 := by
  norm_num [trans,sum_range_succ,row,Nat.choose]
  ring
theorem nine (w : ℝ) : trans 9 w=332*w+8*w^2 := by
  norm_num [trans,sum_range_succ,row,Nat.choose]
  ring
theorem ten (w : ℝ) : trans 10 w=1944-348*w+162*w^2 := by
  norm_num [trans,sum_range_succ,row,Nat.choose]
  ring

theorem zero : trans 6 0=16 ∧ trans 7 0=0 ∧ trans 8 0=174 ∧
    trans 9 0=0 ∧ trans 10 0=1944 := by
  norm_num [six,seven,eight,nine,ten]

def addTo (planar linear dm dp : ℝ) (i : ℕ) :=
  2*planar-linear+(((i:ℝ)+1)*dp-((i:ℝ)-1)*dm)/3

theorem bond :
    addTo 4 0 0 (trans 6 0) 5=40 ∧
    addTo 12 0 (trans 6 0) (trans 8 0) 7=456 ∧
    addTo 42 0 (trans 8 0) (trans 10 0) 9=6100 := by
  norm_num [addTo,six,eight,ten]

theorem symmetry (p : ℝ) : (1-2*p)^2+4*p*(1-p)=1 := by ring

theorem shift (p : ℝ) (h : p*(1-p) ≠ 0) :
    (4+(1-2*p)^2/(p*(1-p)))*(p*(1-p))=1 := by
  rw [add_mul,div_mul_cancel₀ _ h]
  ring

theorem pair (p L : ℝ) (t : ℝ) (h : L=t*p*(1-p)*(1-L)^2) :
    let d:= p^2+L*(p*(1-p))
    d*(1-2*p+d)=(1+t)*(p-d)^2 := by
  dsimp only
  linear_combination p*(1-p)*h

#print axioms six
#print axioms seven
#print axioms eight
#print axioms nine
#print axioms ten
#print axioms zero
#print axioms bond
#print axioms symmetry
#print axioms shift
#print axioms pair
end
end Irreducible192
