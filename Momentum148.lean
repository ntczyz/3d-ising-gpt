import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
namespace Momentum148

abbrev Site := ℤ × ℤ

def dirs : Finset Site := {(1,0), (-1,0), (0,1), (0,-1)}
def hood (r : Site) : Finset Site := dirs.image (r + ·)
def mid (r s : Site) : Finset Site := hood r ∩ hood s

theorem mem_hood (r s : Site) : s ∈ hood r ↔ s-r ∈ dirs := by
  constructor
  · rintro h
    rcases Finset.mem_image.mp h with ⟨a,ha,he⟩
    rw [← he]
    simpa using ha
  · intro h
    exact Finset.mem_image.mpr ⟨s-r,h,by abel⟩

theorem neg_dir (r : Site) : -r ∈ dirs ↔ r ∈ dirs := by
  rcases r with ⟨x,y⟩
  change (-x,-y) ∈ dirs ↔ (x,y) ∈ dirs
  simp only [dirs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem mid_zero (r s : Site) : 0 ∈ mid r s ↔ r ∈ dirs ∧ s ∈ dirs := by
  simp only [mid, Finset.mem_inter, mem_hood, zero_sub, neg_dir]

theorem mid_add (r s : Site) : r+s ∈ (mid r s).erase 0 ↔
    r ∈ dirs ∧ s ∈ dirs ∧ s ≠ -r := by
  have ha : r+s=0 ↔ s = -r := by
    constructor
    · intro h
      calc
        s = (r+s)-r := by abel
        _ = -r := by rw [h]; simp
    · rintro rfl
      simp
  simp only [Finset.mem_erase, mid, Finset.mem_inter, mem_hood,
    show r+s-r=s by abel, show r+s-s=r by abel, ne_eq, ha]
  exact ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩,fun h => ⟨h.2.2,h.2.1,h.1⟩⟩

variable {F : Type*} [Field F]

-- The phase f(d) = exp(i P.d/2) may be taken over any field with reciprocal weights.
def single (f : Site → F) (r s p : Site) :=
  f (p-r) * f (s-p) + f (r-p) * f (p-s)

def both (f : Site → F) (r s p : Site) := f (p-r) * f (p-s)

def w (f : Site → F) (r : Site) := f r + f (-r)

def bulk (f : Site → F) (r s : Site) :=
  (∑ p ∈ mid r s, single f r s p) + (∑ p ∈ mid r s, both f r s p)
    - (if r=s then 8 else 0)

/-- Two steps on a single non-retracing line, or one on each, with disjoint
vertices. The last term removes the direct even-current bridge. -/
def phys (f : Site → F) (r s : Site) :=
  (if r=s then 0 else ∑ p ∈ (mid r s).erase 0, single f r s p) +
  (∑ p ∈ ((mid r s).erase 0).erase (r+s), both f r s p)
  - (if r=s ∧ r ∈ dirs then 1 else 0)

theorem erase_weight (a : Site) (S : Finset Site) (g : Site → F) :
    (∑ p ∈ S.erase a, g p) = (∑ p ∈ S, g p) - (if a ∈ S then g a else 0) := by
  by_cases h : a ∈ S
  · rw [if_pos h, Finset.sum_erase_eq_sub h]
  · simp [Finset.erase_eq_of_not_mem h, h]

theorem retrace (f : Site → F) (hf : ∀ d, f d * f (-d) = 1) (r : Site) :
    (∑ p ∈ mid r r, single f r r p) = 8 := by
  have h : ∀ p, single f r r p = 2 := by
    intro p
    unfold single
    have u := hf (p-r)
    have v := hf (r-p)
    rw [neg_sub] at u v
    rw [u,v]
    ring
  have card : (mid r r).card=4 := by
    rw [mid, Finset.inter_self, hood, Finset.card_image_of_injective _ (add_right_injective r)]
    decide
  simp only [h, Finset.sum_const, card]
  norm_num

theorem weighted_kernel (f : Site → F) (hf : ∀ d, f d * f (-d) = 1) (r s : Site) :
    phys f r s = bulk f r s +
      (if r ∈ dirs ∧ s ∈ dirs then
        (if r=s then 1 else 0) + (if s = -r then 1 else 0) - w f r * w f s
      else 0) := by
  have e : both f r s (r+s) = f s * f r := by
    rw [both, show r+s-r=s by abel, show r+s-s=r by abel]
  simp only [phys, bulk, erase_weight, mid_zero, mid_add, e, w]
  by_cases h : r = s
  · subst s
    rw [retrace f hf]
    have v : f (-r) * f r = 1 := by rw [mul_comm, hf]
    simp only [both, zero_sub, if_pos rfl, true_and, and_self]
    by_cases hs : r ∈ dirs
    · have ha : r ≠ -r := by
        rcases r with ⟨x,y⟩
        change (x,y) ≠ (-x,-y)
        simp only [dirs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hs
        simp only [ne_eq, Prod.mk.injEq]
        omega
      simp only [hs, true_and, if_true, if_neg ha, if_pos ha]
      linear_combination 2 * v
    · simp [hs]
  · simp only [if_neg h, h, false_and, if_false]
    by_cases h₁ : r ∈ dirs
    · by_cases h₂ : s ∈ dirs
      · by_cases h₃ : s = -r
        · subst s
          simp only [neg_neg, h₁, h₂, true_and, if_true, ne_eq, not_true_eq_false, if_false,
            single, both, zero_sub, sub_zero]
          linear_combination hf r
        · simp only [h₁, h₂, true_and, if_true, if_pos h₃, if_neg h₃, ne_eq, h₃, not_false_eq_true, if_false,
            single, both, zero_sub, sub_zero]
          ring
      · simp [h₂]
    · simp [h₁]


theorem shell_diag (u v : F) (h : u*v=1) :
    u^2+v^2-1=(u+v)^2-3 := by
  linear_combination -2*h

theorem shell_turn (u v p q : F) : (u*q+v*p)+(u*p+v*q)=(u+v)*(p+q) := by
  ring

-- In unnormalised even coordinates x and y the shell action has size two.
theorem contact_form (a b x y : F) :
    2*(x^2+y^2)+2*(x*x+y*y)-(a*x+b*y+a*x+b*y)^2 =
    2*(x*(2*(1-a^2)*x-2*a*b*y)+y*(2*(1-b^2)*y-2*a*b*x)) := by
  ring

theorem contact_det (a b : F) :
    2*(1-a^2)*(2*(1-b^2))-(-2*a*b)^2=4*(1-a^2-b^2) := by
  ring

-- Cramer rule after the origin Schur complement.
theorem shell_inverse (l m n o p q x y : F)
    (e : l*x+m*y=p) (f : n*x+o*y=q) :
    (l*o-m*n)*x=o*p-m*q ∧ (l*o-m*n)*y=l*q-n*p := by
  constructor
  · linear_combination o*e-m*f
  · linear_combination l*f-n*e

theorem shell_moment (a b : F) :
    2*(a*((b^2-3)*a+(a*b)*b)+b*((a*b)*a+(a^2-3)*b)) =
    8*a^2*b^2-3*(2*(a^2+b^2)) := by ring

theorem fourth_walk (a b : F) :
    (6*a^4+24*a^2*b^2+6*b^4)-(2*(a^2+b^2))^2 =
    2*(a^4+b^4)+16*a^2*b^2 := by ring

theorem dispersion (l r : ℝ) :
    l^2+l*r+r^2-8=3/4*(l+r)^2+((l-r)/2)^2-8 := by ring

-- m' = -w^T M^2 w. X is the remaining integral of delta^2 against (Mw)^2.
theorem energy_first (l m mp N hx hy X : ℝ) :
    (l*m-N)-N + 3/4*(-l^2*mp-2*l*m+N+m^2)
      + X + 8*mp + 4*(hx^2+hy^2) - m^2 - l*(-l*mp-m)
    = (l/2)*m-5*N/4+(l^2/4+8)*mp+4*(hx^2+hy^2)-m^2/4+X := by
  ring

-- Boundary P_x=pi, d = sqrt(lambda^2 - 4*b^2), k=1/(2b).
theorem boundary_integral (m mp d k : ℝ) (e : d*mp = -m)
    (f : (m^2+2*d*m)*k^2=1) :
    -d^2*mp*k^2-2*d*m*k^2+1/2=m^2*k^2/2 := by
  linear_combination -d*k^2*e-1/2*f

theorem boundary_first (l m mp b k : ℝ) (h : 4*b^2*k^2=1) :
    (l/2)*m-5*(2*b^2)/4+(l^2/4+8)*mp+4*(m*k)^2-m^2/4
      + (-2*mp+(4-b^2)*(m^2*k^2/2))
    = (l/2)*m-5*b^2/2+(l^2/4+6)*mp+3*(4-b^2)*m^2*k^2/2 := by
  linear_combination m^2/4*h

-- Exact scalar elimination for w^T R w, with w = sqrt(2) (a,b).
-- S = [[p,q],[q,r]], H=2(I-vv^T), u=t*z. Equations (I-uSH)(x,y)=S v.
def den (a b p q r u : F) :=
  1-2*u*(p+r-(a^2*p+2*a*b*q+b^2*r)) + 4*u^2*(1-a^2-b^2)*(p*r-q^2)

theorem scalar_elim (a b p q r u x y : F)
    (h₁ : (1-2*u*(p*(1-a^2)-q*a*b))*x-2*u*(q*(1-b^2)-p*a*b)*y=p*a+q*b)
    (h₂ : -2*u*(q*(1-a^2)-r*a*b)*x+(1-2*u*(r*(1-b^2)-q*a*b))*y=q*a+r*b) :
    den a b p q r u * (a*x+b*y)
      = a^2*p+2*a*b*q+b^2*r-2*u*(a^2+b^2)*(p*r-q^2) := by
  unfold den
  linear_combination
    (a*(1-2*u*(r*(1-b^2)-q*a*b))+b*2*u*(q*(1-a^2)-r*a*b))*h₁ +
    (a*2*u*(q*(1-b^2)-p*a*b)+b*(1-2*u*(p*(1-a^2)-q*a*b)))*h₂

theorem null_channel (a b x y : F) (h : a^2+b^2=1) :
    4*(x^2+y^2-(a*x+b*y)^2)=4*(-b*x+a*y)^2 := by
  linear_combination -4*(x^2+y^2)*h

theorem rotate_first (a b : F) :
    -b*((a^2+2*b^2)*a+2*a*b*b)+a*(2*a*b*a+(2*a^2+b^2)*b)
    =3*a*b*(a^2-b^2) := by ring

theorem rotation_exact (a b p q r : F) :
    -b*(p*a+q*b)+a*(q*a+r*b)=a*b*(r-p)+(a^2-b^2)*q := by ring

theorem contact_first_nonzero (a b : ℝ) :
    4*(3*a*b*(a^2-b^2))^2=0 ↔ a=0 ∨ b=0 ∨ a^2=b^2 := by
  simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, or_assoc]
  norm_num

#print axioms scalar_elim
#print axioms null_channel
#print axioms rotate_first
#print axioms rotation_exact
#print axioms contact_first_nonzero
#print axioms weighted_kernel
#print axioms shell_diag
#print axioms shell_turn
#print axioms contact_form
#print axioms contact_det
#print axioms shell_inverse
#print axioms shell_moment
#print axioms fourth_walk
#print axioms dispersion
#print axioms energy_first
#print axioms boundary_integral
#print axioms boundary_first
end Momentum148
