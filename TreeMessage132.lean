import TreeTripod132

namespace TreeMessage132
open Sparse57 (Point)
open TreeGluing132
noncomputable section

/-- A rooted tree can be assembled one rooted child subtree at a time. -/
inductive Tree where
  | leaf
  | attach (parent child : Tree)
  deriving DecidableEq

def links : Tree → Nat
  | .leaf => 0
  | .attach p c => links p+links c+1

/-- Every join requires an actual lattice edge and excludes all extra lattice contacts. -/
inductive Realizes : Tree → Finset Point → Point → Prop where
  | leaf (p : Point) : Realizes .leaf {p} p
  | attach {p c : Tree} {s t : Finset Point} {u v : Point}
      (parent : Realizes p s u) (child : Realizes c t v) (bond : Bond s t u v) :
      Realizes (.attach p c) (s∪t) u

theorem root_mem {T : Tree} {s : Finset Point} {u : Point} (h : Realizes T s u) : u∈s := by
  induction h with
  | leaf p => exact Finset.mem_singleton_self _
  | attach _ _ _ ih _ => exact Finset.mem_union_left _ ih

theorem vertices {T : Tree} {s : Finset Point} {u : Point} (h : Realizes T s u) : s.card=links T+1 := by
  induction h with
  | leaf p => simp [links]
  | attach _ _ h ih jh => rw [Finset.card_union_of_disjoint h.dis,ih,jh,links]; omega

variable {R : Type} [CommSemiring R]

/-- A division-free fold. Each join carries a known common factor of w². -/
def states (w : R) : Tree → R×R
  | .leaf => (1,w^6)
  | .attach p c =>
    let r := states w p
    let b := states w c
    (w^2*r.1*(b.1+b.2),r.2*(w^2*b.1+b.2))

theorem singleton (w : R) (p : Point) : off w {p} p=1 ∧ occupied w {p} p=w^6 := by
  have loc := TreeTripod132.translate w p 0 TreeTripod132.stem
  have sh : Orbit131.shift p TreeTripod132.stem={p} := by simp [Orbit131.shift,TreeTripod132.stem]
  rw [sh,add_zero] at loc
  exact ⟨loc.1.trans (TreeTripod132.single w).1,loc.2.trans (TreeTripod132.single w).2⟩

theorem messages (w : R) {T : Tree} {s : Finset Point} {u : Point} (h : Realizes T s u) :
    states w T=((w^2)^links T*off w s u,(w^2)^links T*occupied w s u) := by
  induction h with
  | leaf p => simp [states,links,(singleton w p).1,(singleton w p).2]
  | @attach p c s t u v _ _ bond ih jh =>
    simp only [states,links,pow_succ,pow_add,ih,jh,attach_off bond w]
    apply Prod.ext
    · dsimp only; ring
    · dsimp only
      calc
        _ = (w^2)^links p*(w^2)^links c*(occupied w s u*(w^2*off w t v+occupied w t v)) := by ring
        _ = _ := by rw [←attach_on bond w]; ring

theorem partition (w : R) {T : Tree} {s : Finset Point} {u : Point} (h : Realizes T s u) :
    (states w T).1+(states w T).2=(w^2)^links T*part w s := by
  rw [messages w h,TreeGluing132.states w s u,mul_add]

theorem formal_partition {T : Tree} {s : Finset Point} {u : Point} (h : Realizes T s u) :
    let w : PowerSeries ℝ := PowerSeries.X
    (states w T).1+(states w T).2=(w^2)^links T*Linked131.Q CubicSupport131.per s :=
  partition _ h

#print axioms formal_partition
end
end TreeMessage132
