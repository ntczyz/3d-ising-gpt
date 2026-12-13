import Speed178Map

namespace Temp186
open Finset
open scoped BigOperators
noncomputable section

def row (a b t u e : ℝ) := (1+t*(a*u+b*e))/2

theorem rowlaw (a b u e : ℝ) :
    row a b 1 u e + row a b (-1) u e = 1 ∧
    row a b 1 u e - row a b (-1) u e = a*u + b*e := by
  unfold row
  constructor <;> ring

theorem rowpos (a b t u e : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a+b < 1)
    (ht : t=1 ∨ t= -1) (hu : u=1 ∨ u= -1) (he : e=1 ∨ e= -1) :
    0 < row a b t u e := by
  unfold row
  rcases ht with rfl|rfl <;> rcases hu with rfl|rfl <;>
    rcases he with rfl|rfl <;> linarith

theorem line_sum (a b : ℝ) (m e : ℕ → ℝ) (N : ℕ)
    (step : ∀ k < N, m k = a*m (k+1) + b*e k) :
    m 0 = (∑ k ∈ range N, b*a^k*e k) + a^N*m N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ih (fun k hk => step k (by omega)),sum_range_succ,step n (by omega),pow_succ]
    ring

theorem raw_bond (a v u c : ℝ) (h : v = c+u^2) :
    1+2*a*u+a^2*v = (1+a*u)^2+a^2*c := by rw [h]; ring

theorem rooted (x y b a u g r : ℝ) (h : 1-a ≠ 0)
    (q : r = x+b*y*(g+u^2/(1-a))) :
    (1-a)*(r-x) = b*y*((1-a)*g+u^2) := by
  rw [q]
  field_simp
  ring

theorem recover (A u b c : ℝ) (h : b-c=4*A*(A-u)) (p : A ≠ 0) :
    u=A-(b-c)/(4*A) := by rw [h]; field_simp

theorem tilted (A s t : ℝ) :
    (2*A-s)*(2*A-t)-s*t = 4*A^2-2*A*(s+t) := by ring

theorem one_flip (C S s : ℝ) (h : S ≠ 0) :
    C/S+(1/S)*(C-S*s) = 2*(C/S)-s := by field_simp; ring

theorem end_flip {I : Type*} [Fintype I]
    (v w r : I → ℝ) (a b c : ℝ) (p : a*b ≠ 0)
    (h : ∑ i, v i * w i * r i = a*c) :
    (∑ i, (v i * w i)/(a*b)*r i) = c/b := by
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div,h]
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp p).2
  field_simp
  ring

#print axioms rowlaw
#print axioms rowpos
#print axioms line_sum
#print axioms raw_bond
#print axioms rooted
#print axioms recover
#print axioms tilted
#print axioms one_flip
#print axioms end_flip
end
end Temp186
