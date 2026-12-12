import Words157Binary
noncomputable section
namespace Words157
open Real

def quartic (u x : ℝ) := (x - (diagD u-crossC u))*cubic u x

theorem constant (u : ℝ) : quartic u 0 = unitR u^4 := by
  unfold quartic cubic diagD crossC diagA crossB unitR
  ring

theorem asymmetry (u : ℝ) :
    quartic u (2*unitR u)-16*quartic u (unitR u/2) =
      -6*u^2*(u-1)^9*(u+1)^7*(u^4+1) := by
  unfold quartic cubic diagD crossC diagA crossB unitR
  ring

theorem asymmetric {u : ℝ} (h : 1<u) :
    quartic u (2*unitR u) ≠ 16*quartic u (unitR u/2) := by
  apply sub_ne_zero.mp
  rw [asymmetry]
  have um := sub_pos.mpr h
  rw [neg_mul,neg_mul,neg_mul,neg_mul]
  exact neg_ne_zero.mpr (by positivity)

def splitFour (u a b c d : ℝ) := ∀ x : ℝ,
    quartic u x = (x-a*unitR u)*(x-b*unitR u)*(x-c*unitR u)*(x-d*unitR u)

theorem split_prod {u a b c d : ℝ} (h : 1<u) (f : splitFour u a b c d) :
    a*b*c*d=1 := by
  have um := sub_pos.mpr (one_lt_pow h (show (2:ℕ)≠0 by norm_num))
  have nz : unitR u^4≠0 := by unfold unitR;positivity
  apply mul_right_cancel₀ nz
  rw [one_mul]
  have e := f 0
  rw [constant] at e
  linarith only [e]

theorem split_gap {u a b c d : ℝ} (h : 1<u) (f : splitFour u a b c d) :
    a+b+c+d ≠ a⁻¹+b⁻¹+c⁻¹+d⁻¹ := by
  intro e
  have t := split_prod h f
  have p : a≠0 ∧ b≠0 ∧ c≠0 ∧ d≠0 := by
    have n : a*b*c*d≠0 := t.symm ▸ one_ne_zero
    simp only [ne_eq,mul_eq_zero,not_or] at n
    exact ⟨n.1.1.1,n.1.1.2,n.1.2,n.2⟩
  obtain ⟨pa,pb,pc,pd⟩ := p
  have l : a+b+c+d=b*c*d+a*c*d+a*b*d+a*b*c := by
    rw [e]
    calc
      _ = (a⁻¹+b⁻¹+c⁻¹+d⁻¹)*(a*b*c*d) := by rw [t,mul_one]
      _ = _ := by field_simp; ring
  apply asymmetric h
  rw [f,f]
  have s := congrArg (fun x : ℝ => x*(unitR u)^4) l
  have z := congrArg (fun x : ℝ => x*(unitR u)^4) t
  dsimp only at s z
  linarith only [s,z]

theorem split_binary {a b c d Q : ℝ} (p : 0<Q)
    (f : splitFour ((exp Q)^8) (exp (a-Q)) (exp (b-Q)) (exp (c-Q)) (exp (d-Q))) :
    Binary a b c d ↔ residual (exp Q)=0 := by
  have l : 1<exp Q := Real.one_lt_exp_iff.mpr p
  have k : 1<(exp Q)^8 := one_lt_pow l (by norm_num)
  have t := split_prod k f
  rw [←exp_add,←exp_add,←exp_add,Real.exp_eq_one_iff] at t
  have g := split_gap k f
  simp only [←Real.exp_neg,neg_sub] at g
  refine classification p (by linarith only [t]) g (fun x => ?_)
  change quartic _ x=0 ↔ _
  rw [f]
  simp only [mul_eq_zero,sub_eq_zero,or_assoc]

#print axioms asymmetry
#print axioms split_prod
#print axioms split_gap
#print axioms split_binary
end Words157
