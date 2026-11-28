import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Hom.Basic
open scoped BigOperators

namespace LatticeCylinder125
variable {E V : Type} [AddCommGroup E] [AddCommGroup V]

-- Horizontal chains at each level and vertical chains crossing each cut.
inductive Tube (E V : Type)
  | top (h : E)
  | layer (h : E) (v : V) (above : Tube E V)

def total : Tube E V → E
  | .top h => h
  | .layer h _ rest => h + total rest

def faces : Tube E V → List E
  | .top _ => []
  | .layer _ _ rest => total rest :: faces rest

def build (d : E →+ V) (base : E) : List E → Tube E V
  | [] => .top base
  | a :: tail => .layer (base-a) (d a) (build d a tail)

def closed (d : E →+ V) (incoming : V) : Tube E V → Prop
  | .top h => d h = incoming
  | .layer h v rest => d h = incoming-v ∧ closed d v rest

theorem total_build (d : E →+ V) (base : E) (a : List E) :
    total (build d base a) = base := by
  induction a generalizing base with
  | nil => rfl
  | cons a tail ih => simp [build,total,ih]

theorem faces_build (d : E →+ V) (base : E) (a : List E) :
    faces (build d base a) = a := by
  induction a generalizing base with
  | nil => rfl
  | cons a tail ih => simp [build,faces,total_build,ih]

theorem build_closed (d : E →+ V) (base : E) (a : List E) :
    closed d (d base) (build d base a) := by
  induction a generalizing base with
  | nil => rfl
  | cons a tail ih => exact ⟨map_sub d base a,ih a⟩

theorem boundary_total (d : E →+ V) (v : V) (t : Tube E V) (h : closed d v t) :
    d (total t) = v := by
  induction t generalizing v with
  | top x => exact h
  | layer x u rest ih =>
    change d (x + total rest) = _
    rw [map_add,h.1,ih u h.2,sub_add_cancel]

theorem reconstruct (d : E →+ V) (v : V) (t : Tube E V) (h : closed d v t) :
    build d (total t) (faces t) = t := by
  induction t generalizing v with
  | top x => rfl
  | layer x u rest ih =>
    simp only [total,faces,build,add_sub_cancel_right,boundary_total d u rest h.2,ih u h.2]

-- Edge increments remain individually weighted, including anisotropic weights.
variable {F : Type} [CommSemiring F] [Fintype E]
def faceStep (d : E →+ V) (weight : E → F) (cap : V → F) (f : E → F) (a : E) : F :=
  ∑ e, weight e * cap (d (a+e)) * f (a+e)

def sourceStep (d : E →+ V) (weight : E → F) (cap : V → F) (f : V → F) (v : V) : F :=
  ∑ e, weight e * cap (v+d e) * f (v+d e)

theorem iterate_sources (d : E →+ V) (weight : E → F) (cap : V → F) (f : V → F) (n : Nat) :
    (faceStep d weight cap)^[n] (f ∘ d) = ((sourceStep d weight cap)^[n] f) ∘ d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    funext a
    simp [faceStep, sourceStep, Function.comp_def]

end LatticeCylinder125


