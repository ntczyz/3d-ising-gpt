import CoverMask132
import CoreBox105

namespace CubeInfluence132
open Sparse57 (Point)
open Incident102 (Edge tip)
open GraphSources105 (deg ends)
open CoverRecurrence132 (incident)
open Thinning132 (footprint)
open CoverMask132 (chance)
open scoped BigOperators
noncomputable section

def tail {D : Finset Point} (origin : D) (e : Edge) := CoreBox105.retract D origin e.1
def head {D : Finset Point} (origin : D) (e : Edge) := CoreBox105.retract D origin (tip e)

theorem true_ends {D : Finset Point} (o : D) {E : Finset Edge} (sub : E⊆CoreBox105.induced D)
    {e : Edge} (he : e∈E) : (tail o e : Point)=e.1 ∧ (head o e : Point)=tip e := by
  have inside := (CoreBox105.induced_spec _ _).mp (sub he)
  exact ⟨CoreBox105.inside _ inside.1,CoreBox105.inside _ inside.2⟩

theorem no_loop {D : Finset Point} (o : D) {E : Finset Edge} (sub : E⊆CoreBox105.induced D)
    {e : Edge} (he : e∈E) : tail o e≠head o e := by
  intro eqn
  have endpoints := congrArg Subtype.val eqn
  rw [(true_ends o sub he).1,(true_ends o sub he).2] at endpoints
  obtain ⟨⟨i,j,k⟩,d⟩ := e
  fin_cases d <;> simp [tip] at endpoints

theorem degree {D : Finset Point} (o : D) {E : Finset Edge} (sub : E⊆CoreBox105.induced D) (v : D) :
    deg (tail o) (head o) E v≤6 := by
  have precise : deg (tail o) (head o) E v=(E.filter (fun e => e∈Degree103.star v.val)).card := by
    calc
      _ = ∑ e∈E,if e∈Degree103.star v.val then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro e he
        have loop := no_loop o sub he
        have eqn := true_ends o sub he
        have contact : e∈Degree103.star v.val ↔ v=tail o e ∨ v=head o e := by
          rw [Degree103.star_spec,←eqn.1,←eqn.2,Subtype.val_inj,Subtype.val_inj]
          tauto
        by_cases a : v=tail o e <;> by_cases b : v=head o e <;> simp_all [ends]
      _ = _ := by
        exact Finset.sum_boole _ _
  rw [precise]
  exact (Finset.card_le_card (show E.filter (fun e => e∈Degree103.star v.val)⊆Degree103.star v.val
    from fun _ h => (Finset.mem_filter.mp h).2)).trans (Degree103.star_card _).le

theorem adjacent_count (e : Edge) : (Degree103.star e.1 ∪ Degree103.star (tip e)).card≤11 := by
  have shared : e∈Degree103.star e.1 ∩ Degree103.star (tip e) :=
    Finset.mem_inter.mpr ⟨(Degree103.star_spec _ _).mpr (Or.inl rfl),(Degree103.star_spec _ _).mpr (Or.inr rfl)⟩
  have nonempty := Finset.card_pos.mpr (show (Degree103.star e.1 ∩ Degree103.star (tip e)).Nonempty from ⟨e,shared⟩)
  have both := Finset.card_union_add_card_inter (Degree103.star e.1) (Degree103.star (tip e))
  rw [Degree103.star_card,Degree103.star_card] at both
  omega

def neighbors {D : Finset Point} (o : D) (E : Finset Edge) (e : Edge) :=
  incident (tail o) (head o) E (footprint (tail o) (head o) {e})

theorem neighbors_card {D : Finset Point} (o : D) {E : Finset Edge} (sub : E⊆CoreBox105.induced D)
    {e : Edge} (he : e∈E) : (neighbors o E e).card≤11 := by
  apply (Finset.card_le_card (t:=Degree103.star e.1∪Degree103.star (tip e)) _).trans (adjacent_count e)
  intro j hj
  obtain ⟨hj,hit⟩ := Finset.mem_filter.mp hj
  have pe := true_ends o sub he
  have pj := true_ends o sub hj
  simp only [footprint,Finset.image_singleton,Finset.mem_union,Finset.mem_singleton] at hit
  simp only [Finset.mem_union,Degree103.star_spec,←pe.1,←pe.2,←pj.1,←pj.2,Subtype.val_inj]
  tauto

theorem marginal {D : Finset Point} (o : D) {E : Finset Edge} (sub : E⊆CoreBox105.induced D)
    {e : Edge} (he : e∈E) (w : ℝ) (hw : 0≤w) (small : w≤1) :
    0≤chance (tail o) (head o) w E e ∧ chance (tail o) (head o) w E e≤(1-w^2)/(1+w^6)^2 := by
  have distinct := no_loop o sub he
  have vertices : footprint (tail o) (head o) {e}={tail o e,head o e} := by
    ext t; simp [footprint]
  have denominator : CoverDuality132.scale (tail o) (head o) (footprint (tail o) (head o) {e}) E w=
      (1+w^deg (tail o) (head o) E (tail o e))*(1+w^deg (tail o) (head o) E (head o e)) := by
    simp [CoverDuality132.scale,vertices,distinct]
  have each (v : D) : 1+w^6≤1+w^deg (tail o) (head o) E v :=
    add_le_add_left (pow_le_pow_of_le_one hw small (degree o sub v)) _
  have pos : 0<1+w^6 := by positivity
  have cap : (1+w^6)^2≤(1+w^deg (tail o) (head o) E (tail o e))*(1+w^deg (tail o) (head o) E (head o e)) := by
    rw [pow_two]
    exact mul_le_mul (each _) (each _) pos.le (pos.le.trans (each _))
  have factor : 0≤1-w^2 := sub_nonneg.mpr (pow_le_one 2 hw small)
  rw [chance,denominator]
  exact ⟨div_nonneg factor ((sq_nonneg _).trans cap),div_le_div_of_nonneg_left factor (sq_pos_of_pos pos) cap⟩

theorem row {D : Finset Point} (o : D) {E : Finset Edge} (sub : E⊆CoreBox105.induced D)
    {e : Edge} (he : e∈E) (w : ℝ) (hw : 0≤w) (small : w≤1) :
    chance (tail o) (head o) w E e*((neighbors o E e).card:ℝ)≤11*(1-w^2)/(1+w^6)^2 := by
  obtain ⟨_,p⟩ := marginal o sub he w hw small
  have size : ((neighbors o E e).card:ℝ)≤11 := by exact_mod_cast neighbors_card o sub he
  calc
    _ ≤ ((1-w^2)/(1+w^6)^2)*11 := mul_le_mul p size (Nat.cast_nonneg _) ((marginal o sub he w hw small).1.trans p)
    _ = _ := by ring

theorem sum_neighbors {D : Finset Point} (o : D) {E : Finset Edge} (sub : E⊆CoreBox105.induced D)
    {e : Edge} (he : e∈E) (w : ℝ) (hw : 0≤w) (small : w≤1) :
    (∑ j∈neighbors o E e,chance (tail o) (head o) w E j)≤11*(1-w^2)/(1+w^6)^2 := by
  have z := marginal o sub he w hw small
  have size : ((neighbors o E e).card:ℝ)≤11 := by exact_mod_cast neighbors_card o sub he
  calc
    _ ≤ ∑ _j∈neighbors o E e,(1-w^2)/(1+w^6)^2 := Finset.sum_le_sum
      (fun j hj => (marginal o sub (Finset.mem_filter.mp hj).1 w hw small).2)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 11*(1-w^2)/(1+w^6)^2 := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right size (z.1.trans z.2)

#print axioms row
#print axioms sum_neighbors
end
end CubeInfluence132
