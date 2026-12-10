import SourceTrail105

namespace LebowitzPath136
open GraphSources105 (ends deg)
open Finset

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

private theorem slide (x r y v : V) (extra n : ℕ) :
    Even (ends x y v+extra+(n+ends x r v)) ↔
      Even (ends r y v+extra+n) := by
  unfold ends
  split_ifs <;> simp only [Nat.even_iff] <;> omega

/-- Select a subset of the indexed bonds with boundary x,j where j is one
of the other three marked vertices. Parallel bonds and loops are allowed. -/
theorem partner (a b : I → V) (T : Finset I) (x y z w : V)
    (H : ∀ v, Even (ends x y v+ends z w v+deg a b T v)) :
    ∃ j, (j=y ∨ j=z ∨ j=w) ∧
      ∃ P⊆T, ∀ v, Even (ends x j v+deg a b P v) := by
  induction' T using Finset.strongInductionOn with T ih generalizing x
  by_cases hit : x=y ∨ x=z ∨ x=w
  · refine ⟨x,hit,∅,Finset.empty_subset _,?_⟩
    intro v
    by_cases hv : v=x <;> simp [ends,deg,hv]
  obtain ⟨xy,xz,xw⟩ := not_or.mp hit |>.imp_right not_or.mp
  have inc : ∃ e∈T, a e=x ∨ b e=x := by
    by_contra! no
    have empty : deg a b T x=0 := Finset.sum_eq_zero (fun e he => by
      obtain ⟨ha,hb⟩ := no e he
      simp [ends,Ne.symm ha,Ne.symm hb])
    simpa [empty,ends,xy,xz,xw] using H x
  obtain ⟨e,he,atx⟩ := inc
  let r := if a e=x then b e else a e
  have orient (v : V) : ends (a e) (b e) v=ends x r v := by
    by_cases ha : a e=x
    · simp [r,ha]
    · have hb := atx.resolve_left ha
      simp [r,ha,hb,ends,Nat.add_comm]
  have rest : ∀ v, Even (ends r y v+ends z w v+deg a b (T.erase e) v) := by
    intro v
    apply (slide x r y v _ _).mp
    have eq : deg a b (T.erase e) v+ends (a e) (b e) v=deg a b T v :=
      Finset.sum_erase_add _ _ he
    rw [←orient,eq]
    exact H v
  obtain ⟨j,hj,P,hP,oddP⟩ := ih (T.erase e) (Finset.erase_ssubset he) r rest
  have neP : e∉P := fun h => Finset.not_mem_erase e T (hP h)
  refine ⟨j,hj,insert e P,Finset.insert_subset he (hP.trans (Finset.erase_subset _ _)),?_⟩
  intro v
  have eq : deg a b (insert e P) v=deg a b P v+ends x r v := by
    simp only [deg,Finset.sum_insert neP,orient]
    exact Nat.add_comm _ _
  rw [eq]
  have m := (slide x r j v 0 (deg a b P v)).mpr (by simpa using oddP v)
  simpa using m

#print axioms partner
end LebowitzPath136
