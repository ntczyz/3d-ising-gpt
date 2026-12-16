import Tilt191
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Turn the kernel-checked partial sums into real estimates for the
ordinary Green function and the weighted square. -/
namespace Green191
open Tilt191 Finset
open scoped BigOperators
noncomputable section
def t : ℝ := 109/500
def s : ℝ := 3/4
def beta : ℝ := 1033/1000
def p := beta*t
def y := p^2*s
def w : ℝ := (a:ℝ)/b
def g : ℝ := (c:ℝ)/d
def term (f : ℕ → ℕ) (i : ℕ) := (f i:ℝ)*w^i
def part (f : ℕ → ℕ) := ∑ i ∈ range 96, term f i
def error (m V : ℕ) := (V:ℝ)*w^96/(1-(m:ℝ)*w)

theorem link :
    w=(p/(4*(1+5*y)))^2 ∧ g=(1-y)/(1+5*y) ∧
    0<w ∧ 441*w<1 ∧ 0<g ∧ 0<y ∧ y<1/25 ∧ 3*p*(1+s)<1+5*y := by
  norm_num [w,a,b,g,c,d,t,s,y,p,beta]

theorem part_eq (f : ℕ → ℕ) (k : ℕ) :
    (b:ℝ)*poly f k/(b:ℝ)^k=∑ i ∈ range k, term f i := by
  have h : (b:ℝ)≠0 := by norm_num [b]
  induction k with
  | zero => simp [poly]
  | succ n ih =>
    rw [sum_range_succ,← ih,poly,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
        pow_succ,term,w,div_pow]
    field_simp
    ring

theorem part96 (f : ℕ → ℕ) : part f=(poly f 96:ℝ)/(b:ℝ)^95 := by
  rw [part, ←part_eq]
  have h : (b:ℝ)≠0 := by norm_num [b]
  rw [show 96=95+1 from rfl,pow_succ]
  field_simp
  ring

theorem cap (f : ℕ → ℕ) (m V : ℕ) (hm : m*a<b) :
    part f+error m V =
    ((gap m:ℝ)*poly f 96 + (V:ℝ)*(a:ℝ)^96)/((gap m:ℝ)*(b:ℝ)^95) := by
  have z : (gap m:ℝ)=(b:ℝ)-(m:ℝ)*a := by
    rw [gap,Nat.cast_sub hm.le,Nat.cast_mul]
  have b0 : 0<(b:ℝ) := by norm_num [b]
  have z0 : 0<(gap m:ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have e : 1-(m:ℝ)*w=(gap m:ℝ)/b := by rw [z,w]; field_simp
  rw [part96,error,e,w,div_pow]
  field_simp
  ring

theorem Nlo : 111/100 ≤ g*part rowN := by
  have h : 111*(d:ℝ)*(b:ℝ)^95 ≤ 100*(c:ℝ)*poly rowN 96 := by exact_mod_cast n_lower
  have d0 : 0<(d:ℝ) := by norm_num [d]
  have b0 : 0<(b:ℝ) := by norm_num [b]
  rw [g,part96,div_mul_div_comm,div_le_div_iff (by norm_num) (by positivity)]
  linarith only [h]

theorem Nhi : g*(part rowN+error 432 (rowN 96)) ≤ 1117/1000 := by
  have h : 1000*(c:ℝ)*((gap 432:ℝ)*poly rowN 96+(rowN 96:ℝ)*(a:ℝ)^96) ≤
    1117*(d:ℝ)*gap 432*(b:ℝ)^95 := by exact_mod_cast n_upper
  have d0 : 0<(d:ℝ) := by norm_num [d]
  have b0 : 0<(b:ℝ) := by norm_num [b]
  have h0 : 0<(gap 432:ℝ) := by norm_num [gap,b,a]
  rw [g,cap _ _ _ gaps.1,div_mul_div_comm,div_le_div_iff (by positivity) (by norm_num)]
  linarith only [h]

def major (n : ℕ) := 7*B n*49^n
set_option maxRecDepth 4096 in
theorem Fhi : g^2*(part rowF+error 441 (major 96)) ≤ 436/100 := by
  have hh : 100*c^2*(gap 441*poly rowF 96+major 96*a^96) ≤ 436*d^2*gap 441*b^95 := f_upper
  have h : 100*(c:ℝ)^2*((gap 441:ℝ)*poly rowF 96+(major 96:ℝ)*(a:ℝ)^96) ≤
    436*(d:ℝ)^2*gap 441*(b:ℝ)^95 := by exact_mod_cast hh
  have d0 : 0<(d:ℝ) := by norm_num [d]
  have b0 : 0<(b:ℝ) := by norm_num [b]
  have h0 : 0<(gap 441:ℝ) := by norm_num [gap,b,a]
  rw [g,div_pow,cap _ _ _ gaps.2,div_mul_div_comm,div_le_div_iff (by positivity) (by norm_num)]
  linarith only [h]

#print axioms link
#print axioms part_eq
#print axioms part96
#print axioms cap
#print axioms Nlo
#print axioms Nhi
#print axioms Fhi
end
end Green191
