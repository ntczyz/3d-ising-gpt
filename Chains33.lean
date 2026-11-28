import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Positivity
namespace Chains33
open scoped BigOperators
variable {ι α : Type*} [Fintype ι] [DecidableEq ι]
-- One observation is the configuration of all arms on the current layer.
def full (k : α → ι → Bool → Bool → ℝ) (a : α)
    (w : (ι → Bool) → ℝ) (s : ι → Bool) :=
  ∑ b : ι → Bool, (∏ i, k a i (b i) (s i))*w b
def localStep (k : α → ι → Bool → Bool → ℝ) (a : α)
    (v : ι → Bool → ℝ) (i : ι) (s : Bool) :=
  ∑ b : Bool, k a i b s*v i b
theorem separated (k : α → ι → Bool → Bool → ℝ) (a : α) (v : ι → Bool → ℝ)
    (s : ι → Bool) : full k a (fun x => ∏ i, v i (x i)) s =
    ∏ i, localStep k a v i (s i) := by
  classical
  unfold full localStep
  simp only [← Finset.prod_mul_distrib]
  have e := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun i b => k a i b (s i)*v i b)
  simpa only [Fintype.piFinset_univ] using e.symm
theorem history_factor (k : α → ι → Bool → Bool → ℝ) (v : ι → Bool → ℝ)
    (l : List α) (s : ι → Bool) :
    (l.foldl (fun w a => full k a w) (fun x => ∏ i, v i (x i))) s =
    ∏ i, (l.foldl (fun f a => localStep k a f) v) i (s i) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    have he : full k a (fun x => ∏ i, v i (x i)) = fun y => ∏ i, localStep k a v i (y i) :=
      funext (separated k a v)
    rw [he,ih]
def edge (q : ℝ) (b z : Bool) := if b=z then 1 else q
def field (q : ℝ) (x y z : Bool) := edge q x z*edge q y z
def forward (q : ℝ) (v : Bool → ℝ) (x y z : Bool) :=
  field q x y z*(v z+q*v (!z))
def pairBoundary (f : Bool → Bool → Bool → ℝ) (n e s w : Bool) (b : Bool) :=
  f w n b*f n e (!b)*f e s b*f s w (!b)
theorem equal_end_fields (q : ℝ) (n e s w : Bool) :
    pairBoundary (field q) n e s w false=pairBoundary (field q) n e s w true := by
  cases n <;> cases e <;> cases s <;> cases w <;> simp [pairBoundary,field,edge] <;> ring_nf <;> simp
def firstVertical (q : ℝ) (x y z : Bool) := field q x y z+q*field q x y (!z)
theorem equal_mixed_fields (q : ℝ) (n e s w : Bool) :
    pairBoundary (firstVertical q) n e s w false=pairBoundary (firstVertical q) n e s w true := by
  cases n <;> cases e <;> cases s <;> cases w <;>
    simp [firstVertical,pairBoundary,field,edge] <;> ring_nf <;> simp
-- N alone has bit 1 in layer one, E alone in layer two, then all 0.
def three (q : ℝ) (x y u v z : Bool) :=
  forward q (forward q (field q x y) u v) false false z
def checker (q : ℝ) (b : Bool) :=
  three q false true false false b * three q true false false true (!b) *
  three q false false true false b * three q false false false false (!b)
theorem third_difference (q : ℝ) :
    checker q false-checker q true =
    q^9*(1-q)^5*(1+q)^6*(1+q^2) := by
  unfold checker three forward field edge
  simp
  ring
theorem strict_split (q : ℝ) (h : 0<q) (hu : q<1) : checker q true<checker q false := by
  apply sub_pos.mp
  rw [third_difference]
  have hh := sub_pos.mpr hu
  positivity
end Chains33


