import Strip191

/-! Explicit slack of the complex field recursion. Numbers are bounds
for the derivative and the imaginary increment, not critical values. -/
namespace Width191
open Strip191 Grow191 Finset
open scoped BigOperators
noncomputable section

def a : ℝ := 207001/1000000
def b : ℝ := 20701/100000
def h : ℝ := 1/2000
def delta : ℝ := 1/10^8
def c : ℝ := 1-2*h^2

theorem slack :
    top<a ∧ a<b ∧ b^2<pos*neg ∧ 0<c ∧ 0<delta ∧
    (a+2*delta)/c<b ∧ 6*delta*7000 < h := by
  norm_num [a,b,top,pos,neg,scale,c,h,delta]

theorem unweighted (u : ℝ) (n : ℕ)
    (_p : 0≤u) (e : u^2 ≤ pos*neg)
    (i j : ℕ) (t : i+j=n) :
    2*u^n ≤ pos^i*neg^j + neg^i*pos^j := by
  have f : 0 ≤ pos := by norm_num [pos,scale]
  have g : 0 ≤ neg := by norm_num [neg,scale]
  have r := pow_le_pow_left (sq_nonneg _) e n
  have w : (u^n)^2 ≤ pos^i*neg^j*(neg^i*pos^j) := by
    rw [←pow_mul,mul_comm n 2,pow_mul]
    apply le_trans r
    rw [←t,pow_add,mul_pow,mul_pow]
    exact le_of_eq (by ring)
  have z := sq_nonneg (pos^i*neg^j-neg^i*pos^j)
  have v : 0≤pos^i*neg^j+neg^i*pos^j := by positivity
  by_contra! o
  have k := mul_pos (sub_pos.mpr o) (show 0<2*u^n+(pos^i*neg^j+neg^i*pos^j) by linarith)
  nlinarith only [z,w,k]

theorem derivative (x y z u : ℝ) (px : 0<x) (py : 0<y)
    (h1 : z ≤ a*(x+y)+2*delta*y) (h2 : c*(x+y) ≤ u) :
    z/u ≤ b := by
  have g := slack.2.2.2.1
  have d := slack.2.2.2.2.1
  have m := (div_lt_iff g).mp slack.2.2.2.2.2.1
  have q : 0<u := lt_of_lt_of_le (by positivity) h2
  have p : 0<b := by norm_num [b]
  rw [div_le_iff q]
  linarith only [h1, mul_le_mul_of_nonneg_left h2 p.le,
    mul_lt_mul_of_pos_right m (add_pos px py), mul_pos d px]

theorem tree (n : ℕ) (f : ℕ → ℝ) (e : ∀ j<n, f j ≤ 7*q^j)
    (im : ℝ) (ineq : im ≤ 6*delta*∑ j ∈ range n, f j) :
    im < h := by
  have u : ∑ j ∈ range n, 7*q^j ≤ 7000 := by
    have g := tail 0 n
    simp only [Nat.zero_add,pow_zero,mul_one,←mul_assoc,←mul_sum] at g
    have v : 0≤q := values.2.2.2.2.1.le
    have x : (∑ j ∈ range n, 7*q^j) = 7*∑ j ∈ range n, q^j := (mul_sum _ _ _).symm
    rw [x]
    linarith only [g,pow_nonneg v n]
  have m := le_trans (sum_le_sum (s:=range n) (fun i hi => e i (mem_range.mp hi))) u
  exact lt_of_le_of_lt (ineq.trans (mul_le_mul_of_nonneg_left m (by norm_num [delta])))
    slack.2.2.2.2.2.2

theorem dress (lambda f df z : ℝ) (j : ℕ) (e : (1-z^2)*df=lambda*(1-f^2)) :
    (1-z^2)*((j+1:ℝ)*f^j*df) = lambda*(j+1:ℝ)*(f^j-f^(j+2)) := by
  rw [pow_add]
  linear_combination ((j:ℝ)+1)*f^j*e

#print axioms slack
#print axioms unweighted
#print axioms derivative
#print axioms tree
#print axioms dress
end
end Width191
