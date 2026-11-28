import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FK26Growth

-- Solve the two swapped active coordinates after fixing the rank-one source to one.
theorem swapped (x u v z : ℝ) (h : z^2-x^2*u*v ≠ 0) :
    z*((z+x*u)/(z^2-x^2*u*v))=1+x*u*((z+x*v)/(z^2-x^2*u*v)) ∧
    z*((z+x*v)/(z^2-x^2*u*v))=1+x*v*((z+x*u)/(z^2-x^2*u*v)) := by
  constructor <;> field_simp <;> ring

theorem secularGap (x u v z : ℝ) (hu : z-x*u≠0) (hv : z-x*v≠0)
    (h : z^2-x^2*u*v≠0) :
    u/(z-x*u)+v/(z-x*v)-(z*(u+v)+2*x*u*v)/(z^2-x^2*u*v) =
    x*z^2*(u-v)^2/((z-x*u)*(z-x*v)*(z^2-x^2*u*v)) := by
  field_simp
  ring

theorem strictGap (x u v z : ℝ) (hx : 0<x) (hz : 0<z) (huv : u≠v)
    (hu : 0<z-x*u) (hv : 0<z-x*v) (h : 0<z^2-x^2*u*v) :
    (z*(u+v)+2*x*u*v)/(z^2-x^2*u*v) < u/(z-x*u)+v/(z-x*v) := by
  apply sub_pos.mp
  rw [secularGap _ _ _ _ hu.ne' hv.ne' h.ne']
  have hw : 0 < (u-v)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
  positivity

-- Any matrix norm can be supplied. The physical proof takes the Euclidean
-- operator norm and normalized positive square roots of the symmetric kernels.
def middle {R : Type*} [Monoid R] (b : Bool → R) (i : Bool) : List Bool → R
  | [] => b i
  | j::w => (b i*b j)*middle b j w

theorem splitProduct {R : Type*} [Monoid R] (b : Bool → R) (i : Bool) (w : List Bool) :
    b i*middle b i w=(b i*b i)*(w.map (fun j => b j*b j)).prod := by
  induction w generalizing i with
  | nil => simp [middle]
  | cons j w ih =>
    simp only [middle,List.map_cons,List.prod_cons,mul_assoc]
    rw [ih j]
    simp [mul_assoc]

def switches (i : Bool) : List Bool → Nat
  | [] => 0
  | j::w => (if i=j then 0 else 1)+switches j w

theorem switchBound {R : Type*} [Monoid R] (b : Bool → R) (norm : R → ℝ)
    (norm0 : ∀ r, 0≤norm r) (submul : ∀ r s, norm (r*s)≤norm r*norm s)
    (cap : ∀ i, norm (b i)≤1) (d : ℝ) (hd : 0≤d)
    (mix : ∀ i j, norm (b i*b j)≤ if i=j then 1 else d) (i : Bool) (w : List Bool) :
    norm (middle b i w)≤d^(switches i w) := by
  induction w generalizing i with
  | nil => simpa [middle,switches] using cap i
  | cons j w ih =>
    simp only [middle,switches,pow_add]
    apply le_trans (submul _ _)
    apply mul_le_mul _ (ih j) (norm0 _) (by positivity)
    by_cases e : i=j <;> simpa [e] using mix i j

-- A two-column path returning to vacuum gives an axis-independent uniform
-- contribution to the open partition sum; identify weights a=t^2.
theorem adjacentPairs (a : ℝ) : 1+a*(a*a)+a*(a*a^2)+a*(a*a^2)=1+a^3+2*a^4 := by ring

-- Two helpers are present on each bulk column, one from each neighboring interval.
def footprint (slowB : Bool) : List (Int × Int) :=
  [(0,0),(-1,0),(1,0),(0,1),(1,1),if slowB then (2,0) else (-1,1)]
theorem packing : ∀ (b : Bool) (y z : Fin 6),
    ((footprint b).filter (fun (u,v) => (((y.val:Int)-u)+3*((z.val:Int)-v))%6 == 0)).length=1 := by decide

end FK26Growth
namespace FK26Growth
open scoped BigOperators

-- A long homogeneous/alternating block can be an entire letter here. Each
-- per-block lower bound is paid once regardless of its length.
def propagate {L : Type*} {n : Nat} (op : L → Fin n → Fin n → ℝ) :
    List L → Fin n → ℝ
  | [], _ => 1
  | i::w, j => ∑ k, op i j k * propagate op w k

theorem sparseInterfaceLower {L : Type*} {n : Nat} (op : L → Fin n → Fin n → ℝ)
    (weight : L → ℝ) (nonneg : ∀ i j k, 0≤op i j k) (pos : ∀ i, 0≤weight i)
    (lo : ∀ i j, weight i≤∑ k, op i j k) (w : List L) (j : Fin n) :
    (w.map weight).prod ≤ propagate op w j := by
  induction w generalizing j with
  | nil => simp [propagate]
  | cons i w ih =>
    simp only [propagate,List.map_cons,List.prod_cons]
    have accum : ∀ q : List L, 0≤(q.map weight).prod := by
      intro q
      induction q with
      | nil => simp
      | cons h q ihq => simpa using mul_nonneg (pos h) ihq
    have hp := accum w
    calc
      _ ≤ (∑ k, op i j k)*(w.map weight).prod := mul_le_mul_of_nonneg_right (lo i j) hp
      _ = ∑ k, op i j k*(w.map weight).prod := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (ih k) (nonneg i j k))

end FK26Growth

