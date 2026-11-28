import CycleLattice132
namespace CycleReturn132
open CycleTrace132 CycleLattice132
open scoped Matrix BigOperators
noncomputable section

def off (w : ℝ) (m : Nat) := (T w^m) 0 0+w^3*(T w^m) 1 0
def filled (w : ℝ) (m : Nat) := w^3*((T w^m) 0 1+w^3*(T w^m) 1 1)

theorem terminal_step (w : ℝ) (m : Nat) :
    off w (m+1)=off w m+filled w m ∧ filled w (m+1)=w^6*off w m+w^4*filled w m := by
  unfold off filled
  rw [pow_succ]
  set P := T w^m
  constructor <;> simp [Matrix.mul_apply,Fin.sum_univ_two,T] <;> ring

-- With m edges there are m+1 sites. Identify both open-chain endpoint
-- states with the finite cubic-lattice subset sums, including their exterior boundary.
theorem true_end (w : ℝ) (m : Nat) :
    off w m=WalkConvergence131.A w (m+1) ∧ filled w m=WalkConvergence131.B w (m+1) := by
  induction m with
  | zero =>
    have empty : RodTransfer131.rod 0=∅ := by decide
    have g0 := (CubicSupport131.ground ∅).mpr rfl
    have base : WalkConvergence131.A w 0=1 ∧ WalkConvergence131.B w 0=0 := by
      simp [WalkConvergence131.A,WalkConvergence131.B,empty,g0]
    rw [WalkConvergence131.stepA,WalkConvergence131.stepB,(WalkConvergence131.initial w).1,base.1,base.2]
    simp [off,filled]; ring
  | succ m ih =>
    rw [(terminal_step w m).1,(terminal_step w m).2,ih.1,ih.2,
      WalkConvergence131.stepA w (m+1),WalkConvergence131.stepB w (m+1),
      WalkConvergence131.states w (m+1)]
    exact ⟨rfl,rfl⟩

theorem open_q (w : ℝ) (m : Nat) :
    WalkConvergence131.q w (m+1)=off w m+filled w m := by
  rw [WalkConvergence131.states,(true_end w m).1,(true_end w m).2]

theorem symmetric (w : ℝ) (m : Nat) : (T w^m) 0 1=(T w^m) 1 0 := by
  have h : (T w)ᵀ=T w := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have c : (T w^m)ᵀ=T w^m := by rw [Matrix.transpose_pow,h]
  exact congrFun (congrFun c 1) 0

theorem cuts (w : ℝ) (m : Nat) :
    Z w (m+1)=WalkConvergence131.q w (m+1)+b w*(T w^m) 1 1 := by
  rw [open_q,Z,pow_succ]
  unfold off filled
  set P := T w^m
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,T,b]
  ring

theorem det_power (w : ℝ) (m : Nat) :
    (T w^m) 0 0*(T w^m) 1 1-(T w^m) 0 1*(T w^m) 1 0=(b w)^m := by
  rw [←Matrix.det_fin_two,Matrix.det_pow,det_T]

-- The scaling clears the apparent w⁻² at w=0. Both physical end marginals
-- are the same by reversal. Independence discards exactly one determinant.
theorem cavity_cleared (w : ℝ) (m : Nat) :
    w^2*(Z w (m+1)*WalkConvergence131.q w (m+1)-
      (WalkConvergence131.q w (m+1))^2)-
    (1-w^2)*(WalkConvergence131.B w (m+1))^2=w^2*(b w)^(m+1) := by
  rw [cuts,open_q,←(true_end w m).2,pow_succ (b w) m,←det_power w m]
  have sy := symmetric w m
  unfold off filled b
  set P := T w^m
  rw [sy]
  ring

def independent (w : ℝ) (m : Nat) :=
  1+(1/w^2-1)*(WalkConvergence131.B w (m+1)/WalkConvergence131.q w (m+1))^2

theorem exact_error (w : ℝ) (m : Nat) (hw : 0<w) :
    Z w (m+1)/WalkConvergence131.q w (m+1)-independent w m=
      (b w)^(m+1)/(WalkConvergence131.q w (m+1))^2 := by
  let Q := WalkConvergence131.q w (m+1)
  let B := WalkConvergence131.B w (m+1)
  have nonzero : Q≠0 := by
    have := WalkConvergence131.q_one_le w (m+1) hw.le
    change 1≤Q at this
    linarith
  have h := cavity_cleared w m
  change w^2*(Z w (m+1)*Q-Q^2)-(1-w^2)*B^2=w^2*(b w)^(m+1) at h
  change Z w (m+1)/Q-(1+(1/w^2-1)*(B/Q)^2)=(b w)^(m+1)/Q^2
  field_simp [hw.ne',nonzero]
  linear_combination Q^3*h

theorem physical_error (w : ℝ) (hw : 0<w) (w1 : w<1) (C : CycleLattice132.Ring m) :
    let Q := WalkConvergence131.q w (m+1)
    let ret := (∑ s∈(carrier C).powerset,w^CubicSupport131.per s)/Q-independent w m
    0<ret ∧ ret=(b w)^(m+1)/Q^2 ∧ ret≤(4/27:ℝ)^(m+1) := by
  dsimp only
  rw [partition,exact_error w m hw]
  have u : 0<b w := by
    rw [←(roots w).2]
    have h:=full_rank w hw w1
    exact mul_pos (lt_of_lt_of_le zero_lt_one h.1) h.2.1
  have q0:=WalkConvergence131.q_one_le w (m+1) hw.le
  have den : 1≤(WalkConvergence131.q w (m+1))^2 := by
    nlinarith only [q0,sq_nonneg (WalkConvergence131.q w (m+1)-1)]
  have upper : b w≤4/27 := by
    have eqn : b w=WalkConvergence131.b w := by unfold b WalkConvergence131.b; ring
    rw [eqn]; exact (WalkConvergence131.b_bounds w hw.le w1.le).2
  refine ⟨div_pos (pow_pos u _) (lt_of_lt_of_le zero_lt_one den),rfl,?_⟩
  apply (div_le_iff (lt_of_lt_of_le zero_lt_one den)).mpr
  exact (pow_le_pow_left u.le upper _).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left den (show 0≤(4/27:ℝ)^(m+1) by positivity))

end
end CycleReturn132
