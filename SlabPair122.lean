import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace SlabPair122
open BigOperators Finset
variable {ι : Type*} [Fintype ι]

def wdg (f g : ι → ℝ) (i j : ι) := f i*g j-g i*f j
def dot (v u : ι → ℝ) := ∑ i,v i*u i

theorem gram (f g x y : ι → ℝ) :
    (∑ i,∑ j,wdg f g i j*wdg x y i j)=
      2*(dot f x*dot g y-dot f y*dot g x) := by
  have fac (a b : ι → ℝ) : (∑ i, ∑ j,a i*b j)=(∑ i,a i)*(∑ j,b j) := by
    simp only [←Finset.mul_sum,←Finset.sum_mul]
  have split (i j : ι) : wdg f g i j*wdg x y i j =
      (f i*x i)*(g j*y j)-(f i*y i)*(g j*x j)-
      (g i*x i)*(f j*y j)+(g i*y i)*(f j*x j) := by unfold wdg; ring
  simp only [split,Finset.sum_add_distrib,Finset.sum_sub_distrib,fac,dot]
  ring

-- On two copies the order-zero propagation has identical columns.
theorem vacuum_cancel (p q r s u v x y t : ℝ) :
    (p*r+t*u)*(q*s+t*y)-(p*s+t*v)*(q*r+t*x) =
      t*(p*r*y+q*s*u-p*s*x-q*r*v)+t^2*(u*y-v*x) := by ring

-- The leading pair-sector map on the surviving wedge is ordinary centering.
theorem one_wedge_step (g b h : ι → ℝ) (t : ℝ) (i j : ι) :
    wdg (fun k => 1+t*g k) (fun k => t*b k) i j =
      t*wdg (fun _ => 1) (fun k => b k-h i) i j + t^2*wdg g b i j := by
  unfold wdg; ring

theorem feature_gram {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (a : ι → Ω → ℝ) (g : ι → ℝ) (V : ι → ℝ) (i : ι) :
    (∑ x,p x*a i x*(∑ j,(a j x-g j)*V j)) =
    ∑ j, (∑ x,p x*a i x*(a j x-g j))*V j := by
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
theorem upper_rows (g : ι → ι → ℝ) (i j : ι) :
    (∑ k, ∑ l, (g i k*g j l+g i l*g j k)) =
      2*((∑ k,g i k)*(∑ l,g j l)) := by
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem separated_pair {v cross prod η : ℝ}
    (gks : prod≤v+cross) (small : cross≤η*prod) :
    (1-η)*prod ≤ v := by nlinarith only [gks,small]
theorem walk_majorant {t : ℝ} (ht : 0≤t) (h3 : 3*t<1) :
    HasSum (fun n : ℕ => (4:ℝ)*3^n*t^(n+1)) (4*t/(1-3*t)) := by
  have base := (hasSum_geometric_of_lt_one (show 0≤3*t by positivity) h3).mul_left (4*t)
  convert base using 1
  · funext n; rw [mul_pow,pow_succ]; ring


theorem example_threshold :
    (11/50:ℝ)*(1+4*(11/50)/(1-3*(11/50)))=671/850 ∧ (671/850:ℝ)<1 := by norm_num

theorem sum_tail {a q : ℝ} (hq : 0≤q) (h1 : q<1) (n : ℕ) :
    HasSum (fun k : ℕ => a*q^(n+k)) (a*q^n/(1-q)) := by
  simpa only [pow_add,div_eq_mul_inv,mul_assoc] using
    (hasSum_geometric_of_lt_one hq h1).mul_left (a*q^n)

end SlabPair122



