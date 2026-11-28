import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PerronSeam
open scoped BigOperators
open Finset Filter
noncomputable section
variable {S : Type} [Fintype S]

def act (A : S → S → ℝ) (v : S → ℝ) (x : S) := ∑ y, A x y*v y
def dot (u v : S → ℝ) := ∑ x, u x*v x
def gate (D : S → ℝ) (A : S → S → ℝ) (x y : S) := D x*A x y*D y

-- Each of the two old wrap lines is removed and reconnected to the
-- other piece. All within-plane and vertical bonds outside them agree.
theorem swap_bonds (r₁ r₂ l₁ l₂ : ℝ) :
    (r₁*l₂+r₂*l₁)-(r₁*l₁+r₂*l₂) = (r₁-r₂)*(l₂-l₁) := by ring

theorem physical_gate (K oldX oldY vertical dx dy : ℝ) :
    Real.exp (K*((oldX+dx+oldY+dy)/2+vertical)) =
      Real.exp (K*dx/2)*Real.exp (K*((oldX+oldY)/2+vertical))*Real.exp (K*dy/2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem tensor_eigen (A : S → S → ℝ) (v : S → ℝ) (lam : ℝ)
    (hv : ∀ x, act A v x = lam*v x) (x : S × S) :
    act (fun i j : S × S => A i.1 j.1*A i.2 j.2)
      (fun i => v i.1*v i.2) x = lam^2*(v x.1*v x.2) := by
  unfold act
  rw [Fintype.sum_prod_type]
  have eq : (∑ i, ∑ j, A x.1 i * A x.2 j * (v i*v j)) =
      (∑ i, A x.1 i*v i)*(∑ j, A x.2 j*v j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq]
  change act A v x.1 * act A v x.2 = _
  rw [hv,hv]
  ring

theorem adjoint (A : S → S → ℝ) (sym : ∀ x y, A x y = A y x) (v w : S → ℝ) :
    dot v (act A w) = dot (act A v) w := by
  unfold dot act
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [sym j i]
  ring

theorem ungate (A : S → S → ℝ) (D w : S → ℝ) (nz : ∀ x, D x ≠ 0) (x : S) :
    act (gate D A) w x / D x = act A (fun y => D y*w y) x := by
  unfold act gate
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  field_simp [nz x]
  ring

-- Exact overlap identity for two finite cross sections; no spectral gap.
theorem overlay (A : S → S → ℝ) (D v w : S → ℝ) (r R : ℝ)
    (sym : ∀ x y, A x y = A y x) (nz : ∀ x, D x ≠ 0)
    (old : ∀ x, act A v x = r*v x) (new : ∀ x, act (gate D A) w x = R*w x) :
    R * dot v (fun x => w x/D x) = r * dot v (fun x => D x*w x) := by
  have h := adjoint A sym v (fun x => D x*w x)
  unfold dot at *
  simp only [← ungate A D w nz, new, old] at h
  simp only [Finset.mul_sum]
  convert h using 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;> ring

-- Rayleigh numerator of the small-section trial vector D^{-1}v.
theorem trial_energy (A : S → S → ℝ) (D v : S → ℝ) (r : ℝ)
    (nz : ∀ x, D x ≠ 0) (old : ∀ x, act A v x = r*v x) :
    dot (fun x => v x/D x) (act (gate D A) (fun x => v x/D x)) = r*dot v v := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have cancel (j : S) : D j*(v j/D j)=v j := by field_simp [nz j]
  have h := ungate A D (fun j => v j/D j) nz x
  simp only [cancel,old] at h
  calc
    _ = v x*(act (gate D A) (fun j => v j/D j) x / D x) := by ring
    _ = _ := by rw [h]; ring

-- Seam derivative for a single plane. It is the two-sided quadratic
-- form of A' between normalized eigenvectors, reduced to a v^2 average.
theorem derivative_form (A : S → S → ℝ) (H v : S → ℝ) (r : ℝ)
    (sym : ∀ x y, A x y=A y x) (old : ∀ x, act A v x=r*v x) :
    dot v (act (fun x y => ((H x+H y)/2)*A x y) v) =
    r*(∑ x, H x*v x^2) := by
  have split (x : S) : act (fun i j => (H i+H j)/2*A i j) v x =
      H x/2*act A v x + act A (fun j => H j/2*v j) x := by
    unfold act
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [dot, split, mul_add, Finset.sum_add_distrib]
  have h := adjoint A sym v (fun j => H j/2*v j)
  unfold dot at h
  rw [h]
  simp only [old, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

-- Differentiate the eigen-equation. Symmetry cancels every occurrence
-- of v', leaving a single-plane seam-energy expectation.
theorem log_perron_derivative (A : ℝ → S → S → ℝ) (v : ℝ → S → ℝ) (lam : ℝ → ℝ)
    (t dl : ℝ) (dv H : S → ℝ) (lp : 0<lam t) (norm : dot (v t) (v t)=1)
    (eig : ∀ s i, act (A s) (v s) i=lam s*v s i)
    (sym : ∀ i j, A t i j=A t j i)
    (dA : ∀ i j, HasDerivAt (fun s => A s i j) ((H i+H j)/2*A t i j) t)
    (dV : ∀ i, HasDerivAt (fun s => v s i) (dv i) t)
    (dL : HasDerivAt lam dl t) :
    HasDerivAt (fun s => Real.log (lam s)) (∑ i, H i*v t i^2) t := by
  let E := fun i j => (H i+H j)/2*A t i j
  have de (i : S) : act E (v t) i + act (A t) dv i = dl*v t i + lam t*dv i := by
    have d := HasDerivAt.sum (u:=Finset.univ) (fun j _ => (dA i j).mul (dV j))
    have e : (fun s => ∑ j, A s i j*v s j) = (fun s => lam s*v s i) :=
      funext (fun s => eig s i)
    rw [e] at d
    simpa [act,E,Finset.sum_add_distrib] using d.unique (dL.mul (dV i))
  have h := Finset.sum_congr (show (Finset.univ : Finset S) = Finset.univ from rfl) (fun i _ => congrArg (v t i * ·) (de i))
  simp only [mul_add,Finset.sum_add_distrib] at h
  change dot (v t) (act E (v t)) + dot (v t) (act (A t) dv) = _ at h
  rw [adjoint (A t) sym (v t) dv] at h
  have hnorm : (∑ i, v t i*(dl*v t i)) = dl := by
    calc
      _ = dl*dot (v t) (v t) := by unfold dot; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [norm,mul_one]
  have c : dot (act (A t) (v t)) dv = ∑ i, v t i*(lam t*dv i) := by
    unfold dot
    simp only [eig]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [c,hnorm] at h
  have hf := derivative_form (A t) H (v t) (lam t) sym (eig t)
  change dot (v t) (act E (v t)) = _ at hf
  have eq : dl / lam t = ∑ i, H i*v t i^2 := by
    apply (div_eq_iff lp.ne').mpr
    linarith
  rw [← eq]
  exact dL.log lp.ne'

-- A seam couples two +/-1 spins. The two products differ by at most
-- two times the number of endpoints whose spins differ.
theorem bond_disagreement (a b c d : Bool) :
    |(if a==b then (1:ℝ) else -1)-(if c==d then 1 else -1)| ≤
      2*((if a==c then 0 else 1)+(if b==d then 0 else 1)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num

-- Treat the tilted small vector as a Rayleigh trial. Positivity alone
-- gives the Rayleigh inequality in the Perron sector.
theorem rayleigh (A : S → S → ℝ) (u w : S → ℝ) (R : ℝ)
    (sym : ∀ i j, A i j=A j i) (ha : ∀ i j, 0≤A i j) (wp : ∀ i, 0<w i)
    (eig : ∀ i, act A w i=R*w i) : dot u (act A u) ≤ R*dot u u := by
  let z (i : S) := u i^2/w i
  have term (i j : S) : 2*(u i*A i j*u j) ≤ z i*A i j*w j + w i*A i j*z j := by
    have t : (u i*w j-u j*w i)^2/(w i*w j)*A i j ≥ 0 :=
      mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos (wp i) (wp j)).le) (ha i j)
    dsimp [z]
    have eq : u i^2/w i*A i j*w j + w i*A i j*(u j^2/w j) - 2*(u i*A i j*u j)
        = (u i*w j-u j*w i)^2/(w i*w j)*A i j := by
      field_simp [(wp i).ne',(wp j).ne']
      ring
    linarith
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => term i j))
  have toForm (a b : S → ℝ) : (∑ i, ∑ j, a i*A i j*b j) = dot a (act A b) := by
    unfold dot act
    simp only [Finset.mul_sum,mul_assoc]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, toForm] at all
  rw [adjoint A sym w z] at all
  have p1 : dot z (act A w) = R*dot u u := by
    unfold dot
    simp only [eig,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [z]
    field_simp [(wp i).ne']
    ring
  have p2 : dot (act A w) z = dot z (act A w) := by simp [dot,mul_comm]
  rw [p2,p1] at all
  linarith

def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem one_site (lo hi a b : Bool) (h1 : lo≤a) (h2 : a≤hi)
    (h3 : lo≤b) (h4 : b≤hi) :
    2*(if a==b then (0:ℝ) else 1) ≤ sgn hi-sgn lo := by
  cases lo <;> cases hi <;> cases a <;> cases b <;> norm_num [sgn, show ¬(true ≤ false) by decide] at *

-- A common monotone coupling sandwiches both systems between the plus
-- and minus systems. The expected spin spread is <=2*m at each endpoint.
theorem coupled_bond (p : S → ℝ) (hp : ∀ i, 0≤p i) (a b c d lo₁ hi₁ lo₂ hi₂ : S → Bool)
    (order₁ : ∀ i, lo₁ i≤a i ∧ a i≤hi₁ i ∧ lo₁ i≤c i ∧ c i≤hi₁ i)
    (order₂ : ∀ i, lo₂ i≤b i ∧ b i≤hi₂ i ∧ lo₂ i≤d i ∧ d i≤hi₂ i)
    (m : ℝ) (bd₁ : ∑ i, p i*(sgn (hi₁ i)-sgn (lo₁ i)) ≤ 2*m)
    (bd₂ : ∑ i, p i*(sgn (hi₂ i)-sgn (lo₂ i)) ≤ 2*m) :
    |∑ i, p i*((if a i==b i then (1:ℝ) else -1)-(if c i==d i then 1 else -1))| ≤ 4*m := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => by
    obtain ⟨ha,hb,hc,hd⟩ := order₁ i
    obtain ⟨he,hf,hg,hh⟩ := order₂ i
    have q1 := one_site _ _ _ _ ha hb hc hd
    have q2 := one_site _ _ _ _ he hf hg hh
    have qb := bond_disagreement (a i) (b i) (c i) (d i)
    exact mul_le_mul_of_nonneg_left (show
      |(if a i==b i then (1:ℝ) else -1)-(if c i==d i then 1 else -1)| ≤
        (sgn (hi₁ i)-sgn (lo₁ i))+(sgn (hi₂ i)-sgn (lo₂ i)) by linarith) (hp i))
  simp only [mul_add,Finset.sum_add_distrib] at h
  simp only [abs_mul,abs_of_nonneg (hp _)]
  linarith

-- Integrate the normalized seam-energy discrepancy up to physical K.
theorem seam_comparison (gap deriv : ℝ → ℝ) (K L m : ℝ) (hk : 0≤K)
    (h0 : gap 0=0)
    (hd : ∀ t ∈ Set.Icc 0 K, HasDerivWithinAt gap (deriv t) (Set.Icc 0 K) t)
    (hc : ∀ t ∈ Set.Ico 0 K, ‖deriv t‖ ≤ 4*m/L) :
    |gap K| ≤ (4*m/L)*K := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hc K (Set.right_mem_Icc.mpr hk)
  simpa [h0, Real.norm_eq_abs] using h

theorem surface_improvement (L K m small big p : ℝ) (hL : 0<L)
    (gap : big-p ≤ 3*(small-big)) (boundary : small-big ≤ 4*m/L*K) :
    (2*L)*(big-p) ≤ 24*K*m := by
  have h := mul_le_mul_of_nonneg_left boundary hL.le
  have c : L*(4*m/L*K) = 4*m*K := by field_simp [ne_of_gt hL]
  rw [c] at h
  linarith only [h,mul_le_mul_of_nonneg_left gap hL.le]

-- Joint near-critical limit. Each fixed-radius estimate can be used
-- eventually; no quantitative scale-uniform continuity is assumed.
theorem critical_limit (err : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (critical : ℕ → ℝ)
    (hpos : ∀ n, 0≤err n)
    (control : ∀ R, ∀ᶠ n in atTop, err n ≤ M R n)
    (fixed : ∀ R, Tendsto (M R) atTop (nhds (critical R)))
    (vanish : Tendsto critical atTop (nhds 0)) : Tendsto err atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR⟩ := ((tendsto_order.mp vanish).2 ε hε).exists
  filter_upwards [control R, (tendsto_order.mp (fixed R)).2 ε hR] with n h1 h2
  simpa [Real.dist_eq, abs_of_nonneg (hpos n)] using lt_of_le_of_lt h1 h2

/-!
Application to simple-cubic periodic strips. Glue two periodic L by 2L
cross sections into a 2L by 2L cross section. Remove the two old wrap
lines and reinsert either the original lines or their crossed pairing,
with strength s from zero to K. At s=0 the two systems coincide.
There are two seam lines of length 2L per layer of 4L^2 sites.

For fixed R and L >= 4R+4, each marked seam bond has a common local
neighborhood in the two graphs containing radius-R cubes about both
endpoints. Condition on the outside spins. Attractiveness couples the two
interiors between minus and plus boundary conditions. By spin flip, the
expected spin spread is twice the plus magnetization. By ferromagnetic
GKS with nonnegative boundary fields, strengthening the defect bonds to
K only increases this magnetization. Shrinking the plus domain to the
radius-R cube increases it again. Thus each endpoint spread is at most
2 m_R^+(K). These Gibbs comparison inputs are mathematical arguments
external to this file. The finite-height comparison is uniform once
height >= 4R+4, so one can take the infinite-height limit after integrating.

At criticality the vanishing of lim_R m_R^+(Kc) is the external theorem
of Aizenman, Duminil-Copin and Sidoravicius (CMP 334, 2015). Each fixed-R
function is continuous as a ratio of finite sums with positive denominator.
For arbitrary widths N, use monotonicity of periodic square-strip pressure
and take L=floor(N/2); N/(2L) tends to one.
-/
theorem joint_critical_seams (K L e gap : ℕ → ℝ) (kc : ℝ) (m : ℕ → ℝ → ℝ)
    (Klim : Tendsto K atTop (nhds kc)) (Lp : ∀ n, 0<L n) (ep : ∀ n, 0≤e n)
    (dyadic : ∀ n, e n ≤ 3*gap n)
    (seam : ∀ R, ∀ᶠ n in atTop, gap n ≤ 4*m R (K n)/L n*K n)
    (finiteBox : ∀ R, ContinuousAt (m R) kc)
    (criticalMag : Tendsto (fun R => m R kc) atTop (nhds 0)) :
    Tendsto (fun n => (2*L n)*e n) atTop (nhds 0) := by
  apply critical_limit _ (fun R n => 24*K n*m R (K n)) (fun R => 24*kc*m R kc)
  · intro n
    exact mul_nonneg (mul_nonneg (by norm_num) (Lp n).le) (ep n)
  · intro R
    filter_upwards [seam R] with n hn
    have hb := surface_improvement (L n) (K n) (m R (K n))
      (gap n+e n) (e n) 0 (Lp n) (by simpa using dyadic n)
      (by simpa using hn)
    simpa using hb
  · intro R
    exact (Klim.const_mul 24).mul ((finiteBox R).tendsto.comp Klim)
  · simpa using criticalMag.const_mul (24*kc)

#print axioms joint_critical_seams
#print axioms tensor_eigen
#print axioms overlay
#print axioms trial_energy
#print axioms log_perron_derivative
#print axioms derivative_form
#print axioms surface_improvement
#print axioms coupled_bond
#print axioms rayleigh
#print axioms seam_comparison
#print axioms critical_limit
end
end PerronSeam








