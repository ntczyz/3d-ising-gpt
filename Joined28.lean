import GibbsCap28
import Octa28

namespace Joined28
open scoped BigOperators
open Octa28
variable {ι κ : Type*}
-- Finite spin sets may vary with both radius and the tested seam edge.
structure CapPath (Ω : Type*) (κ : Type*) where
  weight : ℝ → Ω → ℝ
  obs : ℝ → Ω → ℝ
  bonds : ℝ → κ → Ω → ℝ
  -- Primitive of the local seam error; its endpoint increment enters area.
  primitive : ℝ → ℝ
  density : ℝ → ℝ

def CapPath.E {Ω : Type*} (P : CapPath Ω κ) (S : Finset κ) (t : ℝ) (i : Ω) :=
  ∑ f ∈ S, P.bonds t f i

noncomputable def CapPath.gain {Ω : Type*} [Fintype Ω] (P : CapPath Ω κ)
    (S : Finset κ) (t : ℝ) :=
  GibbsCap28.avg (P.weight t) (P.E S t) (P.obs t) 1 -
  GibbsCap28.avg (P.weight t) (P.E S t) (P.obs t) 0

-- pointwise physical comparison plus two independent interpolation parameters:
-- t on the original seam, s on the cap.
theorem two_paths {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : CapPath Ω κ) (S : Finset κ) (K side : ℝ) (bound : κ → ℝ)
    (hw : ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ i, 0<P.weight t i)
    (inner : ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ f ∈ S,
      |GibbsCap28.cov (P.weight t) (P.E S t) (P.obs t) (P.bonds t f) s| ≤ K*bound f)
    (mirror : ∀ t ∈ Set.Ico (0:ℝ) 1, |P.density t| ≤ side+|P.gain S t|)
    (der : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt P.primitive (P.density t)
      (Set.Icc (0:ℝ) 1) t) :
    |P.primitive 1-P.primitive 0| ≤ side+K*∑ f ∈ S, bound f := by
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' der
  intro t ht
  have h := GibbsCap28.endpoints_by_bond (P.weight t) (P.obs t) S
    (P.bonds t) (hw t ht) K bound (inner t ht)
  exact (mirror t ht).trans (add_le_add_left h side)
/-- Structural estimates left to the actual mixed-octahedron construction.
No local loss bound or asymptotic pressure bound is a field. -/
structure Counts (g : Geometry ι κ) (b : Budget) (G : ℕ → ℝ) (a : ℝ) : Prop where
  bins : ∀ (n : ℕ) (v : ℝ), 0<n → 1≤v → (n:ℝ)≤v^3 → (g.bins n:ℝ)≤b.binCount*v
  strips : ∀ n k, 0<n → k<g.bins n →
    ((g.strip n k).card:ℝ)≤ b.stripCount*n*width k^2
  depth : ∀ n k i, 0<n → k<g.bins n → i∈g.strip n k → width k^3 ≤ g.depth n i
  caps : ∀ n k i, 0<n → k<g.bins n → i∈g.strip n k →
    ((g.caps n i).card:ℝ) ≤ b.capCount*width k^4
  area : ∀ n, 0<n → |G n-a| * (n:ℝ)^2 ≤ b.rim*n+
    ∑ k ∈ Finset.range (g.bins n), ∑ i ∈ g.strip n k, |g.loss n i|

structure AtEdge {Ω : Type*} [Fintype Ω] (P : CapPath Ω κ)
    (S : Finset κ) (K side loss : ℝ) (bound : κ → ℝ) : Prop where
  weight : ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ i, 0<P.weight t i
  correlations : ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ f ∈ S,
      |GibbsCap28.cov (P.weight t) (P.E S t) (P.obs t) (P.bonds t f) s| ≤ K*bound f
  mirror : ∀ t ∈ Set.Ico (0:ℝ) 1, |P.density t| ≤ side+|P.gain S t|
  derivative : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt P.primitive (P.density t)
      (Set.Icc (0:ℝ) 1) t
  readout : loss = P.primitive 1-P.primitive 0

theorem from_gibbs_to_pressure (g : Geometry ι κ) (b : Budget) (K a p : ℝ)
    (hK : 0≤K) (G Q : ℕ → ℝ) (ct : Counts g b G a)
    (Ω : ℕ → ι → Type*) [∀ n i, Fintype (Ω n i)] [∀ n i, Nonempty (Ω n i)]
    (path : ∀ n i, CapPath (Ω n i) κ)
    (model : ∀ n k i, 0<n → k<g.bins n → i∈g.strip n k →
      AtEdge (path n i) (g.caps n i) K (b.side/(width k)^2) (g.loss n i) (g.cov n i))
    (decay : ∀ n k i f, 0<n → k<g.bins n → i∈g.strip n k → f∈g.caps n i →
        g.cov n i f*(g.depth n i)^2 ≤ b.covBound)
    (dyad : ∀ n : ℕ, 0<n → G n=4*n*(Q (2*n)-Q n))
    (bounded : ∃ M : ℝ, ∀ n : ℕ, 0<n → |2*n*(p-Q n)-a|≤M)
    (R : ℕ) (hR : 0<R) (r : ℝ) (h1 : 1≤r) (cube : r^3=R) :
    |p-(2*Q (2*R)-Q R)| * r^5 ≤ b.cost K := by
  apply Octa28.pressure (g := g) (limit := a) _ hK R hR r p h1 cube Q dyad bounded
  refine ⟨ct.bins,ct.strips,ct.depth,ct.caps,decay,?_,ct.area⟩
  intro n k i hn hk hi
  have m := model n k i hn hk hi
  rw [m.readout]
  exact two_paths _ _ _ _ _ m.weight m.correlations m.mirror m.derivative
-- S(n) is the sum of the log partition functions of the three shifted blocks.
noncomputable def mixQ (S : ℕ → ℝ) (n : ℕ) := S n/(2*(n:ℝ)^3)
noncomputable def mixG (S : ℕ → ℝ) (n : ℕ) := (S (2*n)-8*S n)/(4*(n:ℝ)^2)

theorem mixed_dyad (S : ℕ → ℝ) (n : ℕ) (hn : 0<n) :
    mixG S n=4*n*(mixQ S (2*n)-mixQ S n) := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold mixG mixQ
  push_cast
  field_simp [h]; ring

theorem bounded_of_surface (S : ℕ → ℝ) (p a M : ℝ)
    (h : ∀ n : ℕ, 0<n → |2*(n:ℝ)^3*p-S n| ≤ M*n^2) :
    ∃ B : ℝ, ∀ n : ℕ, 0<n → |2*n*(p-mixQ S n)-a|≤B := by
  use M+|a|
  intro n hn
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have hh : 2*n*(p-mixQ S n)=(2*(n:ℝ)^3*p-S n)/n^2 := by
    unfold mixQ
    field_simp [hp.ne']; ring
  rw [hh]
  have hf : |(2*(n:ℝ)^3*p-S n)/n^2|≤M := by
    rw [abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
    exact (div_le_iff (sq_pos_of_pos hp)).2 (h n hn)
  exact (abs_sub _ a).trans (add_le_add_right hf _)

/-- Mixed pressure from raw block logarithms and their boundary-area bound. -/
theorem mixed_pressure (g : Geometry ι κ) (b : Budget) (K a p M : ℝ)
    (hK : 0≤K) (S : ℕ → ℝ) (ct : Counts g b (mixG S) a)
    (Ω : ℕ → ι → Type*) [∀ n i, Fintype (Ω n i)] [∀ n i, Nonempty (Ω n i)]
    (path : ∀ n i, CapPath (Ω n i) κ)
    (model : ∀ n k i, 0<n → k<g.bins n → i∈g.strip n k →
      AtEdge (path n i) (g.caps n i) K (b.side/(width k)^2) (g.loss n i) (g.cov n i))
    (decay : ∀ n k i f, 0<n → k<g.bins n → i∈g.strip n k → f∈g.caps n i →
        g.cov n i f*(g.depth n i)^2 ≤ b.covBound)
    (surface : ∀ n : ℕ, 0<n → |2*(n:ℝ)^3*p-S n| ≤ M*n^2)
    (R : ℕ) (hR : 0<R) (r : ℝ) (h1 : 1≤r) (cube : r^3=R) :
    |p-(2*mixQ S (2*R)-mixQ S R)| * r^5 ≤ b.cost K :=
  from_gibbs_to_pressure g b K a p hK _ _ ct Ω path model decay
    (mixed_dyad S) (bounded_of_surface S p a M surface) R hR r h1 cube
/-- Transfer the *uniform* finite estimates to the limiting single seam.
The spin space may grow with the finite-volume cutoff m. -/
theorem mixed_pressure_limit (g : Geometry ι κ) (b : Budget) (K a p M : ℝ)
    (hK : 0≤K) (S : ℕ → ℝ) (ct : Counts g b (mixG S) a)
    (Ω : ℕ → ι → ℕ → Type*) [∀ n i m, Fintype (Ω n i m)] [∀ n i m, Nonempty (Ω n i m)]
    (path : ∀ n i m, CapPath (Ω n i m) κ) (finiteLoss : ℕ → ι → ℕ → ℝ)
    (model : ∀ n k i m, 0<n → k<g.bins n → i∈g.strip n k →
      AtEdge (path n i m) (g.caps n i) K (b.side/(width k)^2) (finiteLoss n i m) (g.cov n i))
    (limit : ∀ n k i, 0<n → k<g.bins n → i∈g.strip n k →
      Filter.Tendsto (finiteLoss n i) Filter.atTop (nhds (g.loss n i)))
    (decay : ∀ n k i f, 0<n → k<g.bins n → i∈g.strip n k → f∈g.caps n i →
      g.cov n i f*(g.depth n i)^2 ≤ b.covBound)
    (surface : ∀ n : ℕ, 0<n → |2*(n:ℝ)^3*p-S n| ≤ M*n^2)
    (R : ℕ) (hR : 0<R) (r : ℝ) (h1 : 1≤r) (cube : r^3=R) :
    |p-(2*mixQ S (2*R)-mixQ S R)| * r^5 ≤ b.cost K := by
  apply Octa28.pressure (g := g) (limit := a) _ hK R hR r p h1 cube
    (mixQ S) (mixed_dyad S) (bounded_of_surface S p a M surface)
  refine ⟨ct.bins,ct.strips,ct.depth,ct.caps,decay,?_,ct.area⟩
  intro n k i hn hk hi
  apply le_of_tendsto' ((limit n k i hn hk hi).abs)
  intro m
  have h := model n k i m hn hk hi
  rw [h.readout]
  exact two_paths _ _ _ _ _ h.weight h.correlations h.mirror h.derivative
-- Every positive integer radius admits the required real cube root.
-- exp((-5/3)*log R) writes R^(-5/3) without importing complex powers.
theorem rate_at_every_radius (R : ℕ) (hR : 0<R) (error C : ℝ)
    (cert : ∀ r : ℝ, 1≤r → r^3=R → |error| * r^5≤C) :
    |error| ≤ C*Real.exp ((-5/3)*Real.log R) := by
  have hpos : 0<(R:ℝ) := by exact_mod_cast hR
  have hone : 1≤(R:ℝ) := by exact_mod_cast hR
  let z := Real.log R / 3
  have hz : 0≤z := div_nonneg (Real.log_nonneg hone) (by norm_num)
  have hc : (Real.exp z)^3=(R:ℝ) := by
    rw [← Real.exp_nat_mul]
    convert Real.exp_log hpos using 2; dsimp [z]; ring
  have hf := cert (Real.exp z) (Real.one_le_exp hz) hc
  rw [← Real.exp_nat_mul] at hf
  have hs : (-5/3)*Real.log (R:ℝ) = -((5:ℝ)*z) := by dsimp [z]; ring
  rw [hs,Real.exp_neg,← div_eq_mul_inv]
  exact (le_div_iff (Real.exp_pos _)).2 hf
end Joined28







