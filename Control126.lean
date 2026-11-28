import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Pi

namespace Control126
open scoped BigOperators
noncomputable section
variable {Ω : Type} (V : Submodule ℝ (Ω → ℝ))
def Stable (A : (Ω → ℝ) → Ω → ℝ) := ∀ f ∈ V, A f ∈ V
def Known (g : Ω → ℝ) := Stable V (fun f s => g s * f s)

theorem known_one : Known V (fun _ => 1) := by intro f hf; simpa using hf
theorem known_mul {g h : Ω → ℝ} (hg : Known V g) (hh : Known V h) :
    Known V (fun s => g s * h s) := by
  intro f hf
  simpa [mul_assoc] using hg _ (hh f hf)

theorem known_affine {g : Ω → ℝ} (hg : Known V g) (a b : ℝ) :
    Known V (fun s => a+b*g s) := by
  intro f hf
  have h := V.add_mem (V.smul_mem a hf) (V.smul_mem b (hg f hf))
  convert h using 1
  funext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem known_prod {ι : Type} (u : Finset ι) (g : ι → Ω → ℝ)
    (h : ∀ i ∈ u, Known V (g i)) : Known V (fun s => ∏ i ∈ u, g i s) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using known_one V
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi]
    exact known_mul V (h i (Finset.mem_insert_self _ _)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

-- D is the diagonal half-slice interaction, B the other vertical gates,
-- A the gate at the marked site. D and B commute with Z.
theorem localize_vertical {G : Type} [Group G] (D B A Z : G)
    (hd : Commute Z D) (hb : Commute Z B) :
    (D*B*A)⁻¹*Z*(D*B*A) = A⁻¹*Z*A := by
  have h := hd.mul_right hb
  calc
    _ = A⁻¹ * ((D*B)⁻¹ * (Z*(D*B))) * A := by simp [mul_assoc]
    _ = _ := by rw [h.eq, inv_mul_cancel_left]

theorem localize_plane {G : Type} [Group G] (D vertical X : G) (hv : Commute vertical X) :
    X*(D*vertical)*X*(D*vertical)⁻¹ = X*D*X*D⁻¹ := by
  calc
    _ = X*D*(vertical*X*vertical⁻¹)*D⁻¹ := by simp [mul_assoc]
    _ = _ := by rw [hv.eq]; simp

-- A vertical transfer on a single site is proportional to I+qX.
theorem local_gate (flip : Ω → Ω) (invol : ∀ s, flip (flip s)=s)
    (z : Ω → ℝ) (odd : ∀ s, z (flip s) = -z s) (unit : ∀ s, z s*z s=1)
    (q : ℝ) (f : Ω → ℝ) (s : Ω) :
    let g := fun t => z t*(f t+q*f (flip t))
    z s*(g s-q*g (flip s)) = (1+q^2)*f s+2*q*f (flip s) := by
  dsimp
  rw [odd,invol]
  linear_combination (f s+q^2*f s+2*q*f (flip s))*unit s

theorem extract_flip (flip : Ω → Ω) (q : ℝ) (hq : q ≠ 0)
    (h : Stable V (fun f s => (1+q^2)*f s+2*q*f (flip s))) :
    Stable V (fun f s => f (flip s)) := by
  intro f hf
  have h' := V.smul_mem (2*q)⁻¹ (V.sub_mem (h f hf) (V.smul_mem (1+q^2) hf))
  convert h' using 1
  funext s
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp


-- After undoing all other incident edge factors only the new neighbor remains.
theorem extract_neighbor (z y : Ω → ℝ) (unit : ∀ s,z s*z s=1)
    (a b : ℝ) (hb : b ≠ 0) (hz : Known V z)
    (factor : Known V (fun s => a+b*(z s*y s))) : Known V y := by
  have h := known_mul V hz (known_affine V factor (-a/b) (1/b))
  convert h using 1
  funext s
  field_simp
  linear_combination -(b^2)*y s * unit s

-- Incident edges other than the unique new neighbor have known inverse ratios.
theorem strip_known_edges (neighbors : Finset Nat) (invFactor : Nat → Ω → ℝ)
    (total newEdge : Ω → ℝ) (ht : Known V total)
    (hi : ∀ i ∈ neighbors, Known V (invFactor i))
    (peel : ∀ s, total s * (∏ i ∈ neighbors, invFactor i s) = newEdge s) :
    Known V newEdge := by
  simpa only [peel] using known_mul V ht (known_prod V neighbors invFactor hi)

theorem edge_ratio (k u : ℝ) (sgn : u*u=1) :
    (1-k*u)^2 = 1+k^2-2*k*u := by
  linear_combination k^2 * sgn

theorem indicators_of_signs {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ ((ι → Bool) → ℝ))
    (hz : ∀ i : ι, Known S (fun s => if s i then (1:ℝ) else -1))
    (x : ι → Bool) : Known S (fun s => if s=x then 1 else 0) := by
  classical
  let I := fun (i : ι) (s : ι → Bool) => if s i=x i then (1:ℝ) else 0
  have hi (i : ι) : Known S (I i) := by
    have h := known_affine S (hz i) (1/2) (if x i then 1/2 else -1/2)
    convert h using 1
    funext s
    cases hs : s i <;> cases hx : x i <;> norm_num [I,hs,hx]
  have prod := known_prod S Finset.univ I (fun i _ => hi i)
  convert prod using 1
  funext s
  by_cases same : s=x
  · subst s; simp [I]
  · have diff : ∃ i, s i ≠ x i := by
      by_contra! all
      exact same (funext all)
    obtain ⟨i,hd⟩ := diff
    simp only [if_neg same]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [I,hd])

-- If all singleton projections preserve a range containing a nowhere-zero
-- column, the range is the whole state space.
theorem full_of_indicators [Fintype Ω] [DecidableEq Ω]
    (proj : ∀ x : Ω, Known V (fun s => if s=x then 1 else 0))
    (f : Ω → ℝ) (hf : f ∈ V) (hn : ∀ s, f s ≠ 0) : V = ⊤ := by
  apply top_unique
  intro g _
  have h : (∑ x : Ω, (g x / f x) • (fun s => (if s=x then (1:ℝ) else 0)*f s)) ∈ V :=
    V.sum_mem fun x _ => V.smul_mem _ (proj x f hf)
  convert h using 1
  funext s
  simp [Finset.sum_apply,apply_ite,hn]

end
end Control126



