import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ProfileGrade139
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- List actual edges with their two endpoints, allowing either orientation. -/
def ends : List (V × V) → Multiset V
  | [] => 0
  | (x,y)::tail => x ::ₘ y ::ₘ ends tail

def degree (edges : List (V × V)) (v : V) : ℕ := (ends edges).count v
def occupied (P : Finset V) (v : V) : ℕ := if v ∈ P then 1 else 0

def valid (P Q : Finset V) (edges : List (V × V)) : Prop :=
  ∀ v, (degree edges v + occupied P v + occupied Q v) % 2 = 0

theorem sum_degree (edges : List (V × V)) :
    ∑ v, degree edges v = 2*edges.length := by
  unfold degree
  rw [Multiset.sum_count_eq]
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    rcases e with ⟨x,y⟩
    simp [ends,ih]
    omega

theorem sum_occupied (P : Finset V) : ∑ v, occupied P v = P.card := by
  simp [occupied,Finset.sum_boole,Finset.filter_mem_eq_inter]

theorem pointwise (P Q : Finset V) (edges : List (V × V)) (h : valid P Q edges)
    (v : V) : occupied P v ≤ occupied Q v + degree edges v := by
  specialize h v
  by_cases hp : v ∈ P <;> by_cases hq : v ∈ Q <;> simp [occupied,hp,hq] at *
  omega

/-- Bound both orientations of the change in crossing-column count. -/
theorem size_step (P Q : Finset V) (edges : List (V × V)) (h : valid P Q edges) :
    P.card ≤ Q.card + 2*edges.length ∧ Q.card ≤ P.card + 2*edges.length := by
  have one {A B : Finset V} (g : valid A B edges) :
      A.card ≤ B.card + 2*edges.length := by
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => pointwise A B edges g v)
    simpa only [Finset.sum_add_distrib,sum_occupied,sum_degree] using t
  exact ⟨one h, one (fun v => by simpa [Nat.add_right_comm] using h v)⟩

/-- All edges form a perfect matching on the removed columns at a sharp
    decreasing step: degree one there, and degree zero at every other vertex. -/
theorem sharp_iff (P Q : Finset V) (edges : List (V × V)) (h : valid P Q edges) :
    P.card = Q.card + 2*edges.length ↔
    Q ⊆ P ∧ (∀ v, degree edges v = occupied (P \ Q) v) := by
  have cap := pointwise P Q edges h
  have exact_sum : P.card = Q.card + 2*edges.length ↔
      ∑ v, occupied P v = ∑ v, (occupied Q v + degree edges v) := by
    simp only [Finset.sum_add_distrib,sum_occupied,sum_degree]
  rw [exact_sum, Finset.sum_eq_sum_iff_of_le (fun v _ => cap v)]
  constructor
  · intro hloc
    constructor
    · intro v hq
      by_contra hp
      have hv := hloc v (Finset.mem_univ v)
      simp [occupied,hp,hq] at hv
      omega
    · intro v
      have hv := hloc v (Finset.mem_univ v)
      by_cases hp : v ∈ P <;> by_cases hq : v ∈ Q <;>
        simp [occupied,hp,hq] at * <;> omega
  · rintro ⟨sub,hd⟩ v _
    rw [hd v]
    by_cases hp : v ∈ P <;> by_cases hq : v ∈ Q <;>
      simp_all [occupied]
    exact hp (sub hq)

#print axioms sum_degree
#print axioms size_step
#print axioms sharp_iff
end ProfileGrade139
