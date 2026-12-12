import Pauli149Gate
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem grouped (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (z : Config I) (ok : ∀ e ∈ E, pair z e = -1) (x : Label I) :
    back t E * colored z x * forward t E = ∑ y, coef t E x y • colored z y := by
  rw [colored_step t ht lt E z ok]
  simp only [coef,sum_smul]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro G _
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro A _
  simp [ite_smul]

-- Coordinate gates have the same directed transitive closure as whole steps.
inductive Gate (E : Finset (I × I)) : Label I → Label I → Prop
  | site (S : Finset I) (F : Config I) (i : I) (hi : i ∈ S) :
      Gate E (S,F) (S,turn F {i})
  | bond (S : Finset I) (F : Config I) (e : I × I) (he : e ∈ E) (dif : F e.1 ≠ F e.2) :
      Gate E (S,F) (toggle (toggle S e.1) e.2,F)

inductive Trace {X : Type*} (R : X → X → Prop) : X → X → Prop
  | refl (x : X) : Trace R x x
  | step {x y : X} (h : R x y) : Trace R x y
  | trans {x y z : X} (a : Trace R x y) (b : Trace R y z) : Trace R x z

theorem turn_empty (F : Config I) : turn F ∅=F := by
  funext i
  simp [turn]

theorem gate_allowed {E : Finset (I × I)} {x y : Label I} (h : Gate E x y) :
    allowed E x y := by
  cases h with
  | site S F i hi =>
    exact ⟨{i},mem_powerset.mpr (singleton_subset_iff.mpr hi),∅,mem_powerset.mpr (empty_subset _),
      by simp [next,fire]⟩
  | bond S F e he dif =>
    refine ⟨∅,mem_powerset.mpr (empty_subset _),{e},?_,?_⟩
    · simpa [cut,turn_empty] using And.intro he dif
    · rcases e with ⟨i,j⟩
      simp [next,turn_empty,fire]

theorem turn_twice (F : Config I) (i : I) : turn (turn F {i}) {i} = F := by
  funext j
  by_cases h : j=i <;> simp [turn,h]

theorem toggled (S : Finset I) (i : I) : toggle (toggle S i) i = S := by
  by_cases h : i ∈ S <;> simp [toggle,h]

theorem swap_order (S : Finset I) (i j : I) :
    toggle (toggle S i) j=toggle (toggle S j) i := by
  have point (T : Finset I) (a b : I) :
      b ∈ toggle T a ↔ if b=a then b ∉ T else b ∈ T := by
    by_cases h : b=a <;> by_cases k : a ∈ T <;> simp [toggle,h,k]
  ext b
  simp only [point]
  split_ifs <;> simp

theorem gate_back {E : Finset (I × I)} {x y : Label I} (h : Gate E x y) :
    Gate E y x := by
  cases h with
  | site S F i hi =>
    simpa only [turn_twice] using (Gate.site (E:=E) S (turn F {i}) i hi)
  | bond S F e he dif =>
    have q := Gate.bond (toggle (toggle S e.1) e.2) F e he dif
    rw [swap_order S,toggled,toggled] at q
    rwa [swap_order S]

theorem site_trace (E : Finset (I × I)) (S G : Finset I) (F : Config I) (hs : G ⊆ S) :
    Trace (Gate E) (S,F) (S,turn F G) := by
  induction G using Finset.induction_on with
  | empty => rw [turn_empty]; exact .refl _
  | @insert i G hi ih =>
    have hin := insert_subset_iff.mp hs
    have h : turn (turn F G) {i}=turn F (insert i G) := by
      funext j
      by_cases h : j=i <;> simp [turn,h,hi]
    rw [←h]
    exact .trans (ih hin.2) (.step (.site S _ i hin.1))

theorem edge_trace (E : Finset (I × I)) (S : Finset I) (F : Config I)
    (A : List (I × I)) (hs : ∀ e ∈ A, e ∈ cut F E) :
    Trace (Gate E) (S,F) (fire S A,F) := by
  induction A generalizing S with
  | nil => exact .refl _
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    have h := mem_filter.mp (hs (i,j) (by simp))
    exact .trans (.step (.bond S F _ h.1 h.2)) (ih _ (fun e he => hs _ (by simp [he])))

theorem decompose {E : Finset (I × I)} {x y : Label I} (h : allowed E x y) :
    Trace (Gate E) x y := by
  obtain ⟨G,hg,A,ha,rfl⟩ := h
  exact .trans (site_trace E _ G _ (mem_powerset.mp hg))
    (edge_trace E _ _ A.toList (fun e he => mem_powerset.mp ha (mem_toList.mp he)))

theorem reach_iff (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (x y : Label I) :
    Trace (fun i j => 0 < coef t E i j) x y ↔ Trace (Gate E) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | step h => exact decompose ((coef_pos t ht lt _ _ _).mp h)
    | trans _ _ a b => exact .trans a b
  · intro h
    induction h with
    | refl => exact .refl _
    | step h => exact .step ((coef_pos t ht lt _ _ _).mpr (gate_allowed h))
    | trans _ _ a b => exact .trans a b

#print axioms grouped
#print axioms gate_allowed
#print axioms gate_back
#print axioms decompose
#print axioms reach_iff
end
end Pauli149
