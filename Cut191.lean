import All191

/-! Two directed arms cannot begin with the same bond. Cut off one
prescribed direction, then apply the five-direction inequality. -/
namespace Cut191
open Green191 All191 Finset
open scoped BigOperators
noncomputable section

def cross (f n : ℝ) := ((1+5*y)*f-(1-y)*n)/(3*p*(1+s))
def cyclic (n : ℝ) := (1-5*y)/(1-y)*(n-1)
def reduced (c f n : ℝ) := ((1+c^2)*f - 2*c*cross f n)/(1-y)^2
def cost (c f n : ℝ) := (2/5)*(reduced c f n-((1+5*n)/6)^2)

theorem five (a b c d e : ℝ) :
    a*(b+c+d+e)+b*(c+d+e)+c*(d+e)+d*e ≤ (2/5)*(a+b+c+d+e)^2 := by
  linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),
      sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (d-e)]

theorem open_first (G H first back c b : ℝ) (x : first=c*(H-back))
    (z : back=b*(G-first)) (v : c*b=y) :
    (1-y)*(G-first) = G-c*H := by
  rw [←v]
  linear_combination -x+c*z

theorem root_missing (n a : ℝ) (h : n=1+6*a) :
    n-a=(1+5*n)/6 := by linarith

theorem cross_eq (f n j : ℝ)
    (h : (1+5*y)*f=(1-y)*n+3*p*j+3*p*s*j) : j=cross f n := by
  have q : 0<3*p*(1+s) := by norm_num [p,s,beta,t]
  rw [cross,eq_div_iff q.ne']
  linarith only [h]

theorem translated (c f n j u : ℝ)
    (h : (1+5*y)*f=(1-y)*n+3*p*j+3*p*s*j)
    (k : (1-y)^2*u=f-2*c*j+c^2*f) : u=reduced c f n := by
  rw [cross_eq f n j h] at k
  have h0 : 0<(1-y)^2 := by norm_num [p,s,beta,t,y]
  rw [reduced,eq_div_iff h0.ne']
  linarith only [k]

theorem cycle_bound : 0≤cyclic N ∧ cyclic N ≤ 3*(beta-1) := by
  have u := N_bound.2
  norm_num [cyclic,y,p,beta,t,s]
  constructor <;> linarith only [u.1,u.2]

theorem cost_bound {c : ℝ} (hc : c=p ∨ c=p*s) :
    cost c F N ≤ 24/25 := by
  have lo := N_bound.2.1
  have hi := N_bound.2.2
  have fh := F_bound_total.2.2
  have nn : (111/100:ℝ)^2 ≤ N^2 := by nlinarith only [lo,sq_nonneg (N-111/100)]
  rcases hc with rfl | rfl <;>
    norm_num [cost,reduced,cross,p,y,beta,t,s] <;> linarith only [lo,hi,fh,nn]

#print axioms five
#print axioms open_first
#print axioms root_missing
#print axioms cross_eq
#print axioms translated
#print axioms cycle_bound
#print axioms cost_bound
end
end Cut191
