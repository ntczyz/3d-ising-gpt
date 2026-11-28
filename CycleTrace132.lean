import GraphWeight131
import WalkRealRod131
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Notation

namespace CycleTrace132
open scoped BigOperators Matrix
open Matrix
noncomputable section
abbrev Spin := Fin 2
abbrev Mat := Matrix Spin Spin ℝ

def headJoin {n : Nat} (a : Spin) (f : Fin n → Spin) : Fin (n+1) → Spin :=
  Fin.cons (α:=fun _ => Spin) a f
def lastJoin {n : Nat} (f : Fin n → Spin) (z : Spin) : Fin (n+1) → Spin :=
  Fin.snoc (α:=fun _ => Spin) f z

def splitEquiv (n : Nat) : (Fin (n+1) → Spin) ≃ Spin × (Fin n → Spin) where
  toFun f := (f 0,Fin.tail f)
  invFun t := headJoin t.1 t.2
  left_inv f := by simp [headJoin]
  right_inv t := by rcases t with ⟨a,f⟩; simp [headJoin]

theorem sum_spins (n : Nat) (G : (Fin (n+1) → Spin) → ℝ) :
    (∑ f,G f)=∑ a : Spin,∑ f : Fin n → Spin,G (headJoin a f) := by
  simpa [Fintype.sum_prod_type,splitEquiv] using ((splitEquiv n).symm.sum_comp G).symm

def chain (M : Mat) (a z : Spin) {n : Nat} (f : Fin n → Spin) :=
  ∏ i : Fin (n+1),M (headJoin a f i) (lastJoin f z i)

theorem last_shift {n : Nat} (f : Fin (n+1) → Spin) (z : Spin) (i : Fin (n+1)) :
    lastJoin f z i.succ=lastJoin (Fin.tail f) z i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change lastJoin f z (Fin.last (n+1))=lastJoin (Fin.tail f) z (Fin.last n)
    simp [lastJoin]
  · change lastJoin f z j.succ.castSucc=_
    simp [lastJoin,Fin.tail]

theorem chain_cons (M : Mat) (a z c : Spin) {n : Nat} (f : Fin n → Spin) :
    chain M a z (headJoin c f)=M a c*chain M c z f := by
  rw [chain,Fin.prod_univ_succ]
  have first : lastJoin (headJoin c f) z 0=c := by
    change lastJoin (headJoin c f) z (Fin.castSucc (0:Fin (n+1)))=c
    simp only [lastJoin,Fin.snoc_castSucc,headJoin,Fin.cons_zero]
  rw [first]
  simp only [headJoin,Fin.cons_zero,Fin.cons_succ,last_shift,Fin.tail_cons,chain]

theorem open_trace (M : Mat) (n : Nat) (a z : Spin) :
    (∑ f : Fin n → Spin,chain M a z f)=(M^(n+1)) a z := by
  induction n generalizing a with
  | zero =>
    simp [chain,headJoin,lastJoin,Fin.snoc_zero,Fin.prod_univ_one]
  | succ n ih =>
    rw [sum_spins,pow_succ',Matrix.mul_apply]
    simp only [chain_cons,←Finset.mul_sum,ih]

def next {n : Nat} (i : Fin (n+1)) : Fin (n+1) := i+1
def cyclicProduct (M : Mat) {n : Nat} (x : Fin (n+1) → Spin) :=
  ∏ i,M (x i) (x (next i))

theorem rotate {n : Nat} (a : Spin) (f : Fin n → Spin) (i : Fin (n+1)) :
    headJoin a f (next i)=lastJoin f a i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [next,headJoin,lastJoin,Fin.last_add_one]
  · have step : next j.castSucc=j.succ := by
      apply Fin.ext
      simp only [next,Fin.val_add_one]
      split_ifs with h
      · have := j.isLt
        have e := congrArg Fin.val h
        simp at e; omega
      · rfl
    simp [step,lastJoin,headJoin]

theorem closed_trace (M : Mat) (n : Nat) :
    (∑ x : Fin (n+1) → Spin,cyclicProduct M x)=(M^(n+1)).trace := by
  rw [sum_spins]
  have id (a : Spin) (f : Fin n → Spin) : cyclicProduct M (headJoin a f)=chain M a a f := by
    simp only [cyclicProduct,chain,rotate]
  simp only [id,open_trace,Matrix.trace,Matrix.diag]

def T (w : ℝ) : Mat := !![1,w^3;w^3,w^4]
def a (w : ℝ) := 1+w^4
def b (w : ℝ) := w^4-w^6
theorem det_T (w : ℝ) : (T w).det=b w := by simp [T,b,Matrix.det_fin_two]; ring
theorem trace_T (w : ℝ) : (T w).trace=a w := by simp [T,a,Matrix.trace,Fin.sum_univ_two]

theorem ch (w : ℝ) : (T w)^2=a w • T w-b w • (1:Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T,a,b,pow_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def Z (w : ℝ) (n : Nat) := ((T w)^n).trace
theorem recurrence (w : ℝ) (n : Nat) : Z w (n+2)=a w*Z w (n+1)-b w*Z w n := by
  unfold Z
  rw [pow_add,ch,mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one,←pow_succ,
    Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul]
  rfl

def disc (w : ℝ) := (1-w^4)^2+4*w^6
def plus (w : ℝ) := (a w+Real.sqrt (disc w))/2
def minus (w : ℝ) := (a w-Real.sqrt (disc w))/2
theorem roots (w : ℝ) : plus w+minus w=a w ∧ plus w*minus w=b w := by
  have h := Real.sq_sqrt (by unfold disc; positivity : 0≤disc w)
  constructor
  · unfold plus minus; ring
  · unfold plus minus a b disc at *; nlinarith only [h]

theorem exact_trace (w : ℝ) (n : Nat) : Z w n=(plus w)^n+(minus w)^n := by
  have h:=roots w
  refine Nat.twoStepInduction (P:=fun k => Z w k=(plus w)^k+(minus w)^k) ?_ ?_ (fun n ih jh => ?_) n
  · simp [Z,Matrix.trace,Fin.sum_univ_two]; norm_num
  · simpa [Z,trace_T] using h.1.symm
  ·
    change Z w (n+2)=(plus w)^(n+2)+(minus w)^(n+2)
    rw [recurrence,jh,ih,←h.1,←h.2]
    simp only [pow_succ]
    ring

theorem full_rank (w : ℝ) (hw : 0<w) (w1 : w<1) :
    1≤plus w ∧ 0<minus w ∧ minus w<plus w := by
  have sd : 0<Real.sqrt (disc w) := Real.sqrt_pos_of_pos (by unfold disc; positivity)
  have delta : |1-w^4|≤Real.sqrt (disc w) := by
    rw [←Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    unfold disc; nlinarith only [pow_nonneg hw.le 6]
  have high : 1≤plus w := by
    unfold plus a; linarith only [le_abs_self (1-w^4),delta]
  have hb : 0<b w := by
    have one : w^2<1 := by nlinarith only [mul_pos hw (sub_pos.mpr w1),w1]
    have eqn : b w=w^4*(1-w^2) := by unfold b; ring
    rw [eqn]; exact mul_pos (pow_pos hw _) (sub_pos.mpr one)
  have low := (mul_pos_iff_of_pos_left (lt_of_lt_of_le zero_lt_one high)).mp ((roots w).2.symm ▸ hb)
  refine ⟨high,low,?_⟩; unfold plus minus; linarith only [sd]

theorem correction (w : ℝ) (hw : 0<w) (w1 : w<1) (n : Nat) :
    0<Z w n/(plus w)^n-1 ∧ Z w n/(plus w)^n-1=(minus w/plus w)^n ∧
      (minus w/plus w)^n≤(4/27:ℝ)^n := by
  obtain ⟨high,low,_⟩ := full_rank w hw w1
  have hp := lt_of_lt_of_le zero_lt_one high
  have i : Z w n/(plus w)^n-1=(minus w/plus w)^n := by
    rw [exact_trace,add_div,div_self (pow_ne_zero _ hp.ne'),div_pow]; ring
  have key : minus w/plus w≤b w := by
    apply (div_le_iff hp).mpr
    rw [←(roots w).2]
    have h := mul_le_mul_of_nonneg_left (show 1≤(plus w)^2 by nlinarith only [high,sq_nonneg (plus w-1)]) low.le
    nlinarith only [h]
  have hb := (WalkConvergence131.b_bounds w hw.le w1.le).2
  have b_eq : b w=WalkConvergence131.b w := by unfold b WalkConvergence131.b; ring
  exact ⟨i ▸ pow_pos (div_pos low hp) _,i,pow_le_pow_left (div_nonneg low.le hp.le) (key.trans (b_eq ▸ hb)) _⟩

end
end CycleTrace132
