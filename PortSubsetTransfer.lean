import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.ZMod.Basic

/-! An arbitrary transverse layer. Each labelled edge carries its own activity.
The continuation f can be the exact weight of all the remaining layers. -/
namespace IsingPort
open scoped BigOperators
variable {E P R : Type*} [DecidableEq E] [AddCommMonoid P] [CommSemiring R]

def layer (edges : Finset E) (ends : E → P) (w : E → R) (f : P → R) (s : P) : R :=
  ∑ h ∈ edges.powerset, (∏ e ∈ h, w e) * f (s + ∑ e ∈ h, ends e)

theorem layer_empty (ends : E → P) (w : E → R) (f : P → R) (s : P) :
    layer ∅ ends w f s = f s := by simp [layer]

theorem layer_insert (edges : Finset E) {e : E} (he : e ∉ edges)
    (ends : E → P) (w : E → R) (f : P → R) (s : P) :
    layer (insert e edges) ends w f s =
      layer edges ends w f s + w e * layer edges ends w f (s + ends e) := by
  unfold layer
  rw [Finset.sum_powerset_insert he, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  have fresh : e ∉ h := fun hm => he ((Finset.mem_powerset.mp hh) hm)
  rw [Finset.prod_insert fresh, Finset.sum_insert fresh, add_assoc, mul_assoc]

def endpointMask {V : Type*} [DecidableEq V] (a b v : V) : ZMod 2 :=
  (if a = v then 1 else 0) + (if b = v then 1 else 0)

/-- For a cubic layer, instantiate left/right by its actual geometric endpoints.
Addition in the port profile flips each endpoint bit. Parallel edges, if supplied,
are distinguished by their labels in E. -/
theorem kernel_insert {V : Type*} [DecidableEq V] [Fintype V]
    (edges : Finset E) {e : E} (he : e ∉ edges)
    (left right : E → V) (w : E → R) (s target : V → ZMod 2) :
    let mask := fun i => endpointMask (left i) (right i)
    let delta := fun p : V → ZMod 2 => if p = target then (1 : R) else 0
    layer (insert e edges) mask w delta s =
      layer edges mask w delta s + w e * layer edges mask w delta (s + mask e) :=
  layer_insert edges he _ _ _ _

#print axioms layer_empty
#print axioms layer_insert
#print axioms kernel_insert

private def squareEdges : Finset (Fin 4) := insert 0 (insert 1 (insert 2 (insert 3 ∅)))
private def squareEnds (i : Fin 4) := endpointMask i (i+1)

/-- Even empty-port configurations comprise the empty set and the whole square.
The four bond weights remain independent. -/
theorem square_return (w : Fin 4 → R) :
    layer squareEdges squareEnds w
      (fun p : Fin 4 → ZMod 2 => if p = 0 then 1 else 0) 0 =
      1 + w 0 * (w 1 * (w 2 * w 3)) := by
  unfold squareEdges
  simp (disch := decide) only [layer_insert, layer_empty]
  simp (disch := decide) only [if_pos, if_neg, mul_zero, zero_add, add_zero, mul_one]

#print axioms square_return
end IsingPort
