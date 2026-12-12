import Flip159Keep
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner158
open scoped Matrix BigOperators
noncomputable section
namespace Flip159
variable {n k : ℕ}

theorem coefficients {t u v : ℝ} (ht : 0<t) (lt : t<1) (a : u^2=1) (b : v^2=1) :
    0 ≤ stay t u v ∧ 0 ≤ hop t u v := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (a.trans b.symm) with h|h
  · subst u
    rw [(same t v b).1,(same t v b).2]
    constructor <;> nlinarith
  · have e : v= -u := by rw [h,neg_neg]
    rw [e,(opposite t u a).1,(opposite t u a).2]
    constructor <;> nlinarith

theorem step_nonneg (p q : L n → ℝ) (g : L n → L n) (v w : L n)
    (h : 0≤p w ∧ 0≤q w) : 0≤step p q g v w := by
  apply add_nonneg
  · split; exact h.1;exact le_refl _
  split; exact h.2;exact le_refl _

theorem gate_nonneg {t : ℝ} (ht : 0<t) (lt : t<1) (c : U) (hc : c false=false)
    (i : Fin n) (v w : L n) : 0≤gate t c n i v w := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [gate_zero,anchor]
      apply step_nonneg
      rw [show s c=1 by simp [s,spin,hc],mul_one]
      exact coefficients ht lt (by rw [mul_pow,A_sr,mul_pow,s_sq,r_sq,parity_sq];norm_num)
        (r_sq _)
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      rw [gate_succ,inner]
      apply step_nonneg
      exact coefficients ht lt (s_sq _) (r_sq _)

theorem ordered_nonneg (M : Fin k → Sq (L n)) (h : ∀ i v w,0≤M i v w) (v w : L n) :
    0≤ordered k M v w := by
  induction k generalizing v with
  | zero => rw [ordered,Matrix.one_apply];split <;> norm_num
  | succ k ih =>
    rw [ordered,Matrix.mul_apply]
    exact sum_nonneg (fun z _ => mul_nonneg (h 0 v z)
      (ih (Fin.tail M) (fun i => h i.succ) z))

theorem links_nonneg {t : ℝ} (ht : 0<t) (lt : t<1) (c : U) (hc : c false=false)
    (n : ℕ) (u v : L n) : 0 ≤ links t c n u v :=
  ordered_nonneg _ (gate_nonneg ht lt c hc) u v

theorem step_bar (p q f : L n → ℝ) (g : L n → L n)
    (a : ∀ w,f w=parity (g w)*parity w*q w) (v w : L n) :
    step p f g v w=parity v*parity w*step p q g v w := by
  rw [step,step,mul_add]
  congr 1
  · by_cases e : v=w
    · rw [e,←sq,parity_sq,one_mul]
    rw [if_neg e,mul_zero]
  by_cases e : v=g w
  · rw [e,if_pos rfl,if_pos rfl,a]
  rw [if_neg e,if_neg e,mul_zero]

theorem gate_bar (t : ℝ) (c : U) (i : Fin n) (u v : L n) :
    gate t (bar c) n i u v=parity u*parity v*gate t c n i u v := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [gate_zero,gate_zero,anchor,anchor,A_bar]
      apply step_bar
      intro w
      have e : parity (Fin.cons (right (w 0)) (Fin.tail w))= -parity w := by
        rw [parity_cons,phase_right,neg_mul,←parity_cons,Fin.cons_self_tail]
      have f : s (bar c)= -s c := s_left c
      rw [e,f,neg_mul,←sq,parity_sq]
      ring
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      rw [gate_succ,gate_succ,inner]
      apply step_bar
      intro w
      rw [move_parity,←sq,parity_sq,one_mul]

theorem ordered_bar (M N : Fin k → Sq (L n))
    (h : ∀ i v w, N i v w=parity v*parity w*M i v w) (v w : L n) :
    ordered k N v w=parity v*parity w*ordered k M v w := by
  induction k generalizing v with
  | zero =>
    rw [ordered,ordered,Matrix.one_apply]
    by_cases e : v=w
    · rw [e,←sq,parity_sq,one_mul]
    rw [if_neg e,mul_zero]
  | succ k ih =>
    rw [ordered,ordered,Matrix.mul_apply,Matrix.mul_apply,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [h 0,ih (Fin.tail M) (Fin.tail N) (fun i => h i.succ)]
    linear_combination parity v * parity w * M 0 v z * ordered k (Fin.tail M) z w * parity_sq z

theorem links_bar (t : ℝ) (c : U) (n : ℕ) (u v : L n) :
    links t (bar c) n u v=parity u * parity v * links t c n u v :=
  ordered_bar _ _ (gate_bar t c) u v

#print axioms links_nonneg
#print axioms links_bar
end Flip159
