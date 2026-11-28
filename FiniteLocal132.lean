import LocalMask132
namespace FiniteLocal132
open CoverChain132 CoverMask132 LocalMask132 CoverMix132 CoverRecurrence132 CoverEvents132
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def observable (a b : I → V) (w : ℝ) {E : Finset I} (n : ℕ) :=
  (expected a b w (E:=E))^[n]

theorem difference (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I}
    (f : State E → ℝ) (n : ℕ) (A B : State E) :
    |observable a b w n f A-observable a b w n f B|≤
      evolve a b w n (fun x y => |f x-f y|) A B := by
  induction n generalizing A B with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [observable,evolve,Function.iterate_succ_apply'] at *
    rw [expected,expected,lift,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro M _
    have pos : 0≤mask a b w E M := nonnegative a b w hw lt (empty E) M
    rw [←mul_sub,abs_mul,abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_left (ih _ _) pos

theorem average_step (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (f : State E → ℝ) :
    (∑ A : State E,law a b w E A*expected a b w f A)=∑ A : State E,law a b w E A*f A := by
  simp_rw [sample a b w hw lt,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  rw [←Finset.sum_mul]
  exact congrArg (fun x => x*f B) (congrFun (stationary a b w hw lt E) B)

theorem average (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (f : State E → ℝ) (n : ℕ) :
    (∑ A : State E,law a b w E A*observable a b w n f A)=∑ A : State E,law a b w E A*f A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [observable,Function.iterate_succ_apply',average_step a b w hw lt]
    exact ih

theorem uniform (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) (E : Finset I) (α : ℝ)
    (ha : 0≤α) (cap : ∀ e∈E,chance a b w E e*(near a b E e).card≤α)
    (n : ℕ) {e : I} (he : e∈E) (A : State E) :
    |observable a b w n (occupied e) A-∑ B : State E,law a b w E B*occupied e B|≤α^n := by
  let g:=observable a b w n (occupied (E:=E) e)
  have pos (B : State E) : 0≤law a b w E B := div_nonneg
    (weight_pos a b w hw lt B).le (total a b w hw lt E).le
  have dev (B : State E) : |g A-g B|≤α^n :=
    (difference a b w hw lt (occupied e) n A B).trans (local_bound a b w hw lt E α ha cap n he A B)
  rw [←average a b w hw lt (occupied e) n]
  change |g A-∑ B : State E,law a b w E B*g B|≤_
  rw [show g A=∑ B : State E,law a b w E B*g A by rw [←Finset.sum_mul,law_sum a b w hw lt,one_mul],
    ←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ B : State E,law a b w E B*α^n := Finset.sum_le_sum (fun B _ => by
      rw [←mul_sub,abs_mul,abs_of_nonneg (pos B)]
      exact mul_le_mul_of_nonneg_left (dev B) (pos B))
    _ = _ := by rw [←Finset.sum_mul,law_sum a b w hw lt E,one_mul]

theorem occupation (a b : I → V) (w : ℝ) (E : Finset I) (e : I) :
    (∑ B : State E,law a b w E B*occupied e B)=incl a b E {e} w/z a b E w := by
  simp only [law,occupied,mul_ite,mul_one,mul_zero]
  change (∑ B : State E,if e∈B.val then weight a b w B/(∑ C : State E,weight a b w C) else 0)=_
  have eqn (B : State E) : (if e∈B.val then weight a b w B/(∑ C : State E,weight a b w C) else 0)=
      (if e∈B.val then weight a b w B else 0)/(∑ C : State E,weight a b w C) := by split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun B _ => eqn B),←Finset.sum_div]
  unfold weight
  rw [sum_state (E:=E) (fun B => if e∈B then CoveredSources132.term a b w (fun _ => 0) E B else 0),
    sum_state]
  simp [incl,z,CoveredSources132.sumEdges]

/-- Error of the actual nearest-neighbour spin observation after n common-mask updates. -/
theorem ising_error (a b : I → V) (E : Finset I) (K : ℝ) (hk : 0<K) (α : ℝ) (ha : 0≤α)
    (cap : ∀ e∈E,chance a b (Real.exp (-2*K)) E e*(near a b E e).card≤α)
    (n : ℕ) {e : I} (he : e∈E) (distinct : a e≠b e) (A : State E) :
    let w:=Real.exp (-2*K)
    |(4/(1-w^2)*observable a b w n (occupied e) A-1)-
      GibbsMono105.corr E a b K (GraphSources105.ends (a e) (b e))|≤4/(1-w^2)*α^n := by
  let w:=Real.exp (-2*K)
  have hw : 0<w:=Real.exp_pos _
  have lt : w<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have p : 0<1-w^2 := by nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<1+w by positivity)]
  have u:=uniform a b w hw lt E α ha cap n he A
  rw [occupation,edge_correlation a b E he distinct K] at u
  have h:=mul_le_mul_of_nonneg_left u (show 0≤4/(1-w^2) by positivity)
  rw [←abs_of_pos (div_pos (by norm_num : (0:ℝ)<4) p),←abs_mul] at h
  rw [abs_of_pos (div_pos (by norm_num : (0:ℝ)<4) p)] at h
  dsimp only
  change |(4/(1-w^2)*_ -1)-_|≤_
  apply le_trans (le_of_eq (congrArg abs _)) h
  dsimp only
  let f:=observable a b w n (occupied e) A
  let c:=GibbsMono105.corr E a b K (GraphSources105.ends (a e) (b e))
  change 4/(1-w^2)*f-1-c=4/(1-w^2)*(f-(1-w^2)*(1+c)/4)
  field_simp [p.ne']
  ring

#print axioms ising_error
end
end FiniteLocal132
