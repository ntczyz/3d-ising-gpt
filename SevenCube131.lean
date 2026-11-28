import GrowDecision131
import MinimalSector131

namespace SevenCube131
open Sparse57 (Point)
open FiberSize131 AnimalSize131 MinimalSector131

def grid : Finset Point :=
  let z := Finset.Icc (0 : Int) 2
  z ×ˢ (z ×ˢ z)

def hits (s : Finset Point) : Bool := decide
  (∀ d : Fin 3, (∃ p∈s,axis d p=0) ∧ (∃ p∈s,axis d p=2))

def enumerated : Finset (Finset Point) :=
  (grid.powersetCard 7).filter fun s => hits s && GrowDecision131.connected s

theorem same : enumerated=objects 2 := by
  classical
  ext s
  rw [members]
  simp only [enumerated,Finset.mem_filter,Finset.mem_powersetCard,Bool.and_eq_true,
    GrowDecision131.connected_iff,hits,decide_eq_true_eq]
  change (s⊆grid ∧ s.card=7) ∧ touches 2 s ∧ Grow s ↔ s⊆grid ∧ s.card=7 ∧ Grow s ∧ touches 2 s
  tauto

theorem exact_count : enumerated.card=2401 := by native_decide
theorem geometric_count : (objects 2).card=2401 := same ▸ exact_count

end SevenCube131
