import Pair215
namespace Colors215
open Finset
noncomputable section

def tip (x : ℝ) (r : ℕ) :=
  x^(3-r)*(1+x^r)-(if r=2 then x*(1-x)^2/2 else 0)

theorem half_overcount (u : ℝ) (n : ℕ) (hn : n=1 ∨ n=2) :
    n*u - (if n=2 then n*u/2 else 0)=u := by
  rcases hn with rfl|rfl <;> norm_num
  ring

theorem attach (x : ℝ) (r : ℕ) : 2*x^r + (1-x^r) = 1+x^r := by ring

theorem one_extra (K r : ℕ) (h : r ≤ 2) (x : ℝ) :
    x^(K+3-r)*(1+x^r) - (if r=2 then x^(K+1)*(1-x)^2/2 else 0)=x^K*tip x r := by
  rw [show K+3-r=K+(3-r) by omega,pow_add,tip]
  by_cases e : r=2
  · rw [if_pos e,if_pos e,pow_succ]
    ring
  · rw [if_neg e,if_neg e]
    ring

theorem zero_one_two (x : ℝ) :
    tip x 0=2*x^3 ∧ tip x 1=2*x^3+x^2*(1-x) ∧
    tip x 2=2*x^3+2*x^2*(1-x)+x*(1-x)^2/2 := by
  norm_num [tip]
  constructor
  · ring
  · constructor <;> ring

theorem deflate (a b c d V x s : ℝ) (n : a+b+c=V-(d+1)) (edge : b+2*c=s) :
    a*tip x 0+b*tip x 1+c*tip x 2-(2*V-1)*x^3 =
    -(2*d+1)*x^3+s*x^2*(1-x)+c*x*(1-x)^2/2 := by
  obtain ⟨u,v,w⟩ := zero_one_two x
  rw [u,v,w,←edge,show V=a+b+c+(d+1) by linarith]
  ring

theorem degree_sum (d : ℕ) : (d+1)*6-2*d=4*d+6 := by omega

theorem ambient (d u v w : ℝ) (h : u+v+w=d) :
    u*(v+w)+v*(w+u)+w*(u+v)=d^2-(u^2+v^2+w^2) := by rw [←h];ring

theorem secondHead (d : ℕ) (u v : ℕ→ℝ) (h : u 0=1) (e : ∀ j<d,v j=0) :
    (∑ i ∈ range (d+2),v i*u (d+1-i))=v (d+1)+v d*u 1 := by
  rw [sum_range_succ,sum_range_succ,sum_eq_zero (fun i hi => by rw [e i (mem_range.mp hi),zero_mul])]
  rw [show d+1-d=1 by omega,Nat.sub_self,h]
  ring

theorem nextRatio (x : ℝ) : -3*x^3+10*x^2*(1-x)=x^2*(10-13*x) := by ring

#print axioms half_overcount
#print axioms attach
#print axioms one_extra
#print axioms zero_one_two
#print axioms deflate
#print axioms degree_sum
#print axioms ambient
#print axioms secondHead
#print axioms nextRatio
end
end Colors215
