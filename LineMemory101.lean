import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace LineMemory101
open BigOperators
-- The actual transfer-algebra result is generic over real weights.
structure Table (R : Type*) where
  a : R
  b : R
  c : R
  d : R

variable {R : Type*} [CommRing R]
def det (W : Table R) := W.a*W.d-W.b*W.c
def append (W : Table R) (p q h k : R) : Table R :=
  ⟨(W.a*p+W.b*q)*h,(W.a*q+W.b*p)*k,
   (W.c*p+W.d*q)*h,(W.c*q+W.d*p)*k⟩

theorem determinant_step (W : Table R) (p q h k : R) (unit : h*k=1) :
    det (append W p q h k)=det W*(p^2-q^2) := by
  calc
    det (append W p q h k) = det W*(p^2-q^2)*(h*k) := by simp [det,append]; ring
    _ = _ := by rw [unit,mul_one]

theorem line_det (W : Table R) (p q : R) (fields : List (R×R))
    (units : ∀ hk∈fields, hk.1*hk.2=1) :
    det (fields.foldl (fun w hk => append w p q hk.1 hk.2) W) =
      det W*(p^2-q^2)^fields.length := by
  induction fields generalizing W with
  | nil => simp
  | cons hk hs ih =>
    simp only [List.foldl_cons,List.length_cons]
    rw [ih _ (fun j hj => units j (by simp [hj])), determinant_step _ _ _ _ _
      (units hk (by simp)), pow_succ _ hs.length]
    ring

theorem covariance (a b c d Z : ℝ) (total : Z=a+b+c+d) (pos : Z≠0) :
    (a-b-c+d)/Z - ((a+b-c-d)/Z)*((a-b+c-d)/Z) =
      4*(a*d-b*c)/Z^2 := by
  field_simp
  rw [total]
  ring

-- Common lower bounds on conditional covariances persist under a
-- mixture when the conditional means are positively correlated (FKG).
theorem mixture {I : Type*} (s : Finset I) (w a b h : I → ℝ) (eps : ℝ)
    (weights : ∀ i∈s,0≤w i) (unit : ∑ i∈s,w i=1)
    (pointwise : ∀ i∈s, eps≤h i-a i*b i)
    (fkg : (∑ i∈s,w i*a i)*(∑ i∈s,w i*b i) ≤ ∑ i∈s,w i*(a i*b i)) :
    eps ≤ (∑ i∈s,w i*h i) - (∑ i∈s,w i*a i)*(∑ i∈s,w i*b i) := by
  have bound := Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (pointwise i hi) (weights i hi))
  simp only [←Finset.sum_mul,unit,one_mul,mul_sub,Finset.sum_sub_distrib] at bound
  linarith
open Filter

/-- Four cylinder probabilities suffice for the thermodynamic passage. A
uniform lower bound on the word probability makes the limit quotient valid. -/
theorem cylinder_limit (a b c d : ℕ → ℝ) (A B C D ε η : ℝ)
    (ha : Tendsto a atTop (nhds A)) (hb : Tendsto b atTop (nhds B))
    (hc : Tendsto c atTop (nhds C)) (hd : Tendsto d atTop (nhds D))
    (hη : 0<η) (mass : ∀ n, η≤a n+b n+c n+d n)
    (gap : ∀ n, ε*(a n+b n+c n+d n)^2 ≤ 4*(a n*d n-b n*c n)) :
    ε ≤ 4*(A*D-B*C)/(A+B+C+D)^2 := by
  have ht := ((ha.add hb).add hc).add hd
  have hm : η ≤ A+B+C+D := le_of_tendsto_of_tendsto'
    tendsto_const_nhds ht mass
  apply (le_div_iff (sq_pos_of_pos (hη.trans_le hm))).2
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (ht.pow 2))
    (tendsto_const_nhds.mul ((ha.mul hd).sub (hb.mul hc))) gap

end LineMemory101
