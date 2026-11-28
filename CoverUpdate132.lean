import CoverChain132
namespace CoverUpdate132
open CoveredSources132 Thinning132 CoverDuality132 CoverChain132
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

/-- The complete transition is specified by these inclusion probabilities, without a spin sum. -/
theorem inclusion (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1)
    {E M : Finset I} (sub : M⊆E) (A : State E) :
    let J:=Thinning132.footprint a b M
    (∑ B : State E,if M⊆B.val then transition a b w A B else 0)=
      if void a b J A.val then (1-w^2)^M.card/scale a b J E w else 0 := by
  classical
  let J:=Thinning132.footprint a b M
  let t:=weight a b w A
  let r:=fun s : V → Bool => row w a b (CoverEvents132.flip s) E
  let d:=fun s : V → Bool => density w a b s E A.val
  have hT : t≠0 := (weight_pos _ _ w hw lt A).ne'
  have hS := (CoverRecurrence132.scale_pos a b E J w hw.le).ne'
  have entry (B : State E) :
      (if M⊆B.val then transition a b w A B else 0)=
        ∑ s : V → Bool,(d s/t)*((if M⊆B.val then density w a b (CoverEvents132.flip s) E B.val else 0)/r s) := by
    by_cases h : M⊆B.val <;> simp [h,transition,d,t,r]
  simp_rw [entry]
  rw [Finset.sum_comm]
  have conditioned (s : V → Bool) :
      (∑ B : State E,(d s/t)*((if M⊆B.val then density w a b (CoverEvents132.flip s) E B.val else 0)/r s))=
      ((1-w^2)^M.card/t)*(if pins J true s then d s else 0) := by
    rw [←Finset.mul_sum,←Finset.sum_div,sum_state (E:=E)
      (fun B => if M⊆B then density w a b (CoverEvents132.flip s) E B else 0),forced_row w a b _ sub]
    simp only [pin_flip]
    change _*((_*(if pins J true s then r s else 0))/r s)=_
    split_ifs <;> field_simp [(row_pos a b _ w hw E).ne',show r s≠0 from (row_pos a b _ w hw E).ne',hT] <;> ring
  rw [Finset.sum_congr rfl (fun s _ => conditioned s),←Finset.mul_sum]
  have c:=pin_column a b J E A.val (Finset.mem_powerset.mp A.property) w
  change scale a b J E w*(∑ s : V → Bool,if pins J true s then d s else 0)=
    if void a b J A.val then t else 0 at c
  change _=(if void a b J A.val then _/scale a b J E w else 0)
  rw [show (∑ s : V → Bool, if pins J true s then d s else 0)=
    (if void a b J A.val then t else 0)/scale a b J E w from
      (eq_div_iff hS).mpr (by rw [mul_comm];exact c)]
  split_ifs <;> field_simp [hT,hS]

/-- Inclusion probabilities determine signed weights on the finite bond lattice. -/
theorem determine {E : Finset I} (f g : State E → ℝ)
    (eqn : ∀ B : State E,(∑ A : State E,if B.val⊆A.val then f A else 0)=
      ∑ A : State E,if B.val⊆A.val then g A else 0) : f=g := by
  classical
  funext B
  have induct (n : ℕ) : ∀ C : State E,E.card-C.val.card=n → f C=g C := by
    intro C size
    induction n using Nat.strong_induction_on generalizing C with
    | h n ih =>
      have z:=eqn C
      have self : C.val⊆C.val := Finset.Subset.rfl
      rw [←Finset.add_sum_erase _ _ (Finset.mem_univ C),←Finset.add_sum_erase _ (fun A : State E =>
        if C.val⊆A.val then g A else 0) (Finset.mem_univ C),if_pos self] at z
      have rest : ∀ A∈Finset.univ.erase C,
          (if C.val⊆A.val then f A else 0)=(if C.val⊆A.val then g A else 0) := by
        intro A hA
        by_cases sub : C.val⊆A.val
        · have ne : C.val≠A.val := fun same => (Finset.mem_erase.mp hA).1 (Subtype.ext same.symm)
          have hlt:=Finset.card_lt_card (sub.ssubset_of_ne ne)
          have cap:=Finset.card_le_card (Finset.mem_powerset.mp A.property)
          rw [if_pos sub,if_pos sub,ih _ (by omega) A rfl]
        · simp [sub]
      rw [Finset.sum_congr rfl rest] at z
      simp only [if_pos self] at z
      exact add_right_cancel z
  exact induct _ B rfl

def update {E : Finset I} (a b : I → V) (w : ℝ) (μ : State E → ℝ) (B : State E) :=
  ∑ A : State E,μ A*transition a b w A B

theorem fixed_iff {E : Finset I} (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) (μ : State E → ℝ) :
    update a b w μ=μ ↔ ∀ M : State E,
      (∑ B : State E,if M.val⊆B.val then μ B else 0)=
        ((1-w^2)^M.val.card/scale a b (Thinning132.footprint a b M.val) E w)*
        ∑ A : State E,if void a b (Thinning132.footprint a b M.val) A.val then μ A else 0 := by
  classical
  have pushes (M : State E) :
      (∑ B : State E,if M.val⊆B.val then update a b w μ B else 0)=
        ((1-w^2)^M.val.card/scale a b (Thinning132.footprint a b M.val) E w)*
        ∑ A : State E,if void a b (Thinning132.footprint a b M.val) A.val then μ A else 0 := by
    let k := (1-w^2)^M.val.card/scale a b (Thinning132.footprint a b M.val) E w
    have each (B : State E) : (if M.val⊆B.val then update a b w μ B else 0)=
        ∑ A : State E,μ A*(if M.val⊆B.val then transition a b w A B else 0) := by
      by_cases h : M.val⊆B.val <;> simp [update,h]
    simp_rw [each]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    rw [←Finset.mul_sum,inclusion a b w hw lt (Finset.mem_powerset.mp M.property)]
    change μ A*(if _ then k else 0)=k*(if _ then μ A else 0)
    split_ifs <;> ring
  constructor
  · intro fixed M
    simpa only [fixed] using pushes M
  · intro h
    exact determine _ _ (fun M => (pushes M).trans (h M).symm)

#print axioms inclusion
#print axioms fixed_iff
end
end CoverUpdate132
