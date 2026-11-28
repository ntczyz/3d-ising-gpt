import CoverRecurrence132
namespace CoverChain132
open GraphSources105 CoveredSources132 Thinning132
open CoverEvents132 (spinWeight)
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

abbrev State (E : Finset I) := {A : Finset I // A∈E.powerset}
def empty (E : Finset I) : State E := ⟨∅,by simp⟩
def weight (a b : I → V) (w : ℝ) {E : Finset I} (A : State E) :=
  term a b w (fun _ => 0) E A.val

theorem sum_state {E : Finset I} (f : Finset I → ℝ) :
    (∑ A : State E,f A.val)=∑ A∈E.powerset,f A :=
  (Finset.sum_attach _ f)

theorem weight_pos (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (A : State E) :
    0<weight a b w A := by
  have t : 0<1-w^2 := by nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<1+w by positivity)]
  exact mul_pos (pow_pos t _) (Finset.prod_pos (fun v _ => CoverEvents132.site_pos _ hw _ _))

theorem density_nonneg (a b : I → V) (s : V → Bool) (w : ℝ) (hw : 0≤w) (lt : w≤1)
    (E A : Finset I) : 0≤density w a b s E A := by
  have t : 0≤1-w^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr lt) (show 0≤1+w by positivity)]
  rw [factor]
  apply mul_nonneg (pow_nonneg t _) (Finset.prod_nonneg _)
  intro v _
  have aa : 0≤active (s v) := by cases s v <;> norm_num [active]
  have bb : 0≤base w (s v) := by cases s v <;> simp [base,hw]
  positivity

theorem total_bond (a b : I → V) (s : V → Bool) (w : ℝ) (e : I) :
    takeBond w a b s e + skipBond w a b s e=if s (a e)=s (b e) then 1 else w := by
  cases l : s (a e) <;> cases h : s (b e) <;> simp [takeBond,skipBond,base,active,l,h]
  ring

theorem row_pos (a b : I → V) (s : V → Bool) (w : ℝ) (hw : 0<w) (E : Finset I) :
    0<row w a b s E := Finset.prod_pos (fun e _ => by rw [total_bond];split_ifs <;> positivity)

theorem empty_bound (a b : I → V) (s : V → Bool) (w : ℝ) (hw : 0≤w) (lt : w≤1) (E : Finset I) :
    (w^2)^E.card*row w a b s E≤density w a b s E ∅ := by
  unfold row density
  simp only [Finset.prod_empty,Finset.sdiff_empty,one_mul]
  rw [←Finset.prod_const,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro e _
    rw [total_bond]; split_ifs <;> positivity
  · intro e _
    rw [total_bond]
    cases l : s (a e) <;> cases h : s (b e) <;> simp [skipBond,base,l,h,pow_two] <;>
      nlinarith only [mul_nonneg hw (sub_nonneg.mpr lt),
        mul_nonneg (sq_nonneg w) (sub_nonneg.mpr lt),mul_nonneg (sub_nonneg.mpr lt) (show 0≤1+w by positivity)]

/-- Sample spins conditional on A, flip all spins, then independently thin the minus-minus bonds. -/
def transition (a b : I → V) (w : ℝ) {E : Finset I} (A B : State E) :=
  ∑ s : V → Bool,(density w a b s E A.val / weight a b w A)*
    (density w a b (CoverEvents132.flip s) E B.val / row w a b (CoverEvents132.flip s) E)

theorem nonnegative (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (A B : State E) :
    0≤transition a b w A B :=
  Finset.sum_nonneg (fun s _ => mul_nonneg
    (div_nonneg (density_nonneg a b s w hw.le lt.le E A.val) (weight_pos a b w hw lt A).le)
    (div_nonneg (density_nonneg a b _ w hw.le lt.le E B.val) (row_pos a b _ w hw E).le))

theorem stochastic (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (A : State E) :
    (∑ B : State E,transition a b w A B)=1 := by
  unfold transition
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,←Finset.sum_div,sum_state,row_sum,
    div_self (row_pos a b _ w hw _).ne',mul_one]
  rw [←Finset.sum_div,mass]
  exact div_self (weight_pos a b w hw lt A).ne'

theorem balance (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (A B : State E) :
    weight a b w A*transition a b w A B=weight a b w B*transition a b w B A := by
  let f := fun (C D : State E) (s : V → Bool) => density w a b s E C.val*
    density w a b (CoverEvents132.flip s) E D.val/row w a b s E
  have prod (C D : State E) : weight a b w C*transition a b w C D=∑ s,f C D s := by
    rw [transition,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [row_flip]
    dsimp [f]
    field_simp [(weight_pos a b w hw lt C).ne',(row_pos a b s w hw E).ne']
    ring
  rw [prod,prod,←(@CoverEvents132.flip V).sum_comp (f B A)]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only [f]
  rw [row_flip,show CoverEvents132.flip (CoverEvents132.flip s)=s from
    CoverEvents132.flip.left_inv s,mul_comm]

theorem fixed (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (B : State E) :
    (∑ A : State E,weight a b w A*transition a b w A B)=weight a b w B := by
  simp only [balance a b w hw lt (B:=B),←Finset.mul_sum,stochastic a b w hw lt,mul_one]

theorem reset (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (A : State E) :
    (w^2)^E.card ≤ transition a b w A (empty E) := by
  let p := fun s => density w a b s E A.val/weight a b w A
  have sumP : (∑ s,p s)=1 := by
    dsimp only [p]; rw [←Finset.sum_div,mass]
    exact div_self (weight_pos a b w hw lt A).ne'
  calc
    _ = ∑ s,p s*(w^2)^E.card := by rw [←Finset.sum_mul,sumP,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (density_nonneg a b s w hw.le lt.le E A.val)
        (weight_pos a b w hw lt A).le)
      exact (le_div_iff (row_pos a b _ w hw E)).mpr (empty_bound a b _ w hw.le lt.le E)

#print axioms fixed
#print axioms reset
end
end CoverChain132
