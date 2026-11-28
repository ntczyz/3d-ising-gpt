import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace TiltedCluster
open scoped BigOperators
open Finset

-- Hölder for a product of three factors, with positive normalizations
-- already divided out. Normalization is by the cubic moment under mu.
theorem holder_three {S : Type} [Fintype S] (mu f g h : S → ℝ)
    (hm : ∀ s, 0≤mu s) (hf : ∀ s, 0≤f s) (hg : ∀ s, 0≤g s) (hh : ∀ s, 0≤h s)
    (nf : ∑ s, mu s*(f s)^3 = 1) (ng : ∑ s, mu s*(g s)^3 = 1)
    (nh : ∑ s, mu s*(h s)^3 = 1) : ∑ s, mu s*(f s*g s*h s) ≤ 1 := by
  have amgm (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
      3*(a*b*c) ≤ a^3+b^3+c^3 := by
    nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
      (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (c-a)))]
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset S))
    (fun s _ => mul_le_mul_of_nonneg_left (amgm _ _ _ (hf s) (hg s) (hh s)) (hm s))
  simp only [mul_add, Finset.sum_add_distrib, nf,ng,nh] at bound
  calc
    ∑ s, mu s*(f s*g s*h s) = (∑ s, mu s*(3*(f s*g s*h s)))/3 := by
      rw [eq_div_iff (by norm_num : (3:ℝ)≠0), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ 1 := by linarith

-- Conditional on an input layer the three upper spins are independent.
-- Their means are m0,m1,m2, so this is the probability they all agree.
noncomputable def pEq (a b c : ℝ) := ((1+a)*(1+b)*(1+c)+(1-a)*(1-b)*(1-c))/8

theorem pEq_formula (a b c : ℝ) : pEq a b c = (1+a*b+b*c+c*a)/4 := by
  unfold pEq
  ring

theorem pEq_upper {a b c t T : ℝ} (ha : |a|≤t) (hb : |b|≤T) (hc : |c|≤T) :
    pEq a b c ≤ (1+T^2+2*t*T)/4 := by


  have pair (x y U V : ℝ) (hx : |x|≤U) (hy : |y|≤V) : x*y ≤ U*V :=
    calc x*y ≤ |x*y| := le_abs_self _
         _ = |x| * |y| := abs_mul _ _
         _ ≤ U*V := mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)
  rw [pEq_formula]
  linarith [pair _ _ _ _ ha hb,pair _ _ _ _ hb hc,pair _ _ _ _ hc ha]

-- Three-color the upward faces by x-y (mod 3). Each color consists
-- of vertex-disjoint triples. These are the two resulting bounds on
-- exp(3*row pressure), after removing the (2*cosh K)^3 factor.
def branch0 (p R : ℝ) := 1+(R-1)*p
noncomputable def branch1 (p d R : ℝ) := d*(1+(R-1)*p)/R

theorem balance_quadratic (p q d R : ℝ) (hr : 0<R) :
    branch0 p R = branch1 q d R ↔ p*R^2 + (1-p-d*q)*R - d*(1-q) = 0 := by
  unfold branch0 branch1
  rw [eq_div_iff hr.ne']
  constructor <;> intro h <;> linarith only [h]

theorem optimal_crossing (p q d r R : ℝ) (hp : 0≤p) (hq : q≤1)
    (hd : 0≤d) (hr : 0<r) (hR : 0<R)
    (eq : branch0 p r = branch1 q d r) :
    branch0 p r ≤ max (branch0 p R) (branch1 q d R) := by
  by_cases h : r≤R
  · apply le_trans _ (le_max_left _ _)
    unfold branch0
    linarith [mul_nonneg (sub_nonneg.mpr h) hp]
  · apply le_trans _ (le_max_right _ _)
    rw [eq]
    unfold branch1
    rw [div_le_div_iff hr hR]
    nlinarith [mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hq)) (sub_nonneg.mpr (le_of_not_ge h))]

-- Rational variables: q=exp(2K), R=exp(12 theta). All remaining
-- arithmetic can be checked exactly before taking a logarithm.
noncomputable def sixBound (q R : ℝ) :=
  let t := (q-1)/(q+1)
  let T := (q^3-1)/(q^3+1)
  let d := (q+1/q-1)^3
  let p := (1+T^2+2*t*T)/4
  let u := (1+3*T^2)/4
  ((q+1)^2/q)^3 * (max (branch0 p R) (branch1 u d R))^2

theorem near_critical_certificate : sixBound (14/9) (16949/9238) =
    301717423482655027519038239401/2299445207620296854892350976 := by
  norm_num [sixBound,branch0,branch1,max_def]


noncomputable def bitWeight (m : ℝ) (b : Bool) := if b then (1+m)/2 else (1-m)/2

-- The local tilted Boltzmann factor is exp(-3 theta) times R if all
-- three upper spins agree and times 1 otherwise. R=exp(12 theta).
theorem local_cost (a b c R : ℝ) :
    (∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
        bitWeight a i*bitWeight b j*bitWeight c k*
        (if i=j ∧ j=k then R else 1)) = 1+(R-1)*pEq a b c := by
  simp [Fintype.sum_bool,bitWeight,pEq]
  ring

-- The three upward triangles meeting vertex (x,y) have different
-- anchor colors x-y mod 3. The coloring descends to periods divisible by 3.
theorem colors_at_vertex (x y : Int) :
    (x-y)%3 ≠ (x-1-y)%3 ∧ (x-y)%3 ≠ (x-(y-1))%3 ∧
      (x-1-y)%3 ≠ (x-(y-1))%3 := by omega

/-!
## From the six-site test to a bulk bound

C is the transfer between adjacent (111) planes with three equal forward
couplings K. Use the test vector exp(theta E_tri), theta≥0.
The exact row sum is A^N exp(J E_tri), where N is the number of sites in
one plane, J=(log cosh(3K)-log cosh(K))/4 and A=2 cosh(K) exp(J).
Conditional on the input, the output bits are independent. Write m_i
for their means; m_i is tanh(K times the sum of the three input spins
touching output i).

Partition the N upward triangles by the color x-y of their anchors
modulo 3. It suffices to take transverse periods divisible by 3 for
the bulk limit. Every triangular bond occurs once, and triangles of
each color are vertex disjoint (colors_at_vertex). Apply holder_three
to the three normalized color factors. Within each color independence
makes its third moment a product over triangles. Per triangle, the
logarithm of the resulting upper bound is -theta plus one third of
log(1+(R-1)p), where R=exp(12 theta). local_cost computes its local
probability p of three equal independent upper spins.

The three stars needed for that probability touch only six input
sites. For all of them |m| ≤ T=tanh(3K). If the lower triangle is mixed
(energy -1), its anchor's |m|=t=tanh(K); hence p ≤ (1+T²+2tT)/4.
For a uniform triangle (energy 3), p ≤ (1+3T²)/4. These bounds use
pEq_upper. Multiplying by the row sum and dividing by the trial vector
adds (J-theta) times the input triangle energy. Bounding by the larger
case uniformly over all input states gives the Collatz upper bound

p3 ≤ log(2 cosh K) + (1/3) log max {1+p_minus(R-1),
                                      d(1+p_plus(R-1))/R},

d=exp(12J). At positive K the first branch increases, the second
decreases, and at R=1 the second equals d>1. The unique crossing is
above 1 and is the positive root of balance_quadratic. optimal_crossing
checks its optimality for this local bound. All terms retain K. For
rational q=exp(2K), any rational R≥1 gives a rational bound on exp(6p3);
near_critical_certificate is one such example.

The formal checks cover the local product expectation, three-factor
Hölder, coloring, probability inequalities, algebraic minimization
and the integer-rational certificate. The lattice assembly and limiting
argument in this note use the standard transfer-matrix pressure and
the Collatz bound. The numerical bound concerns the infinite lattice;
it uses no fitted critical exponent.
-/
#print axioms local_cost
#print axioms colors_at_vertex
#print axioms holder_three
#print axioms pEq_upper
#print axioms optimal_crossing
#print axioms near_critical_certificate
end TiltedCluster


