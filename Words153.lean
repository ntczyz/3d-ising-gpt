import Return150

/-! A zero-coupling auxiliary point reduces to an operator polynomial.
    Uniform decay of its nonprincipal eigenvalue ratios. -/
open Mirror150 Return150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Words153
variable {I : Type*} [Fintype I] [DecidableEq I]

def g (x : ℝ) := x*(2+x)/4
def G (M : Sq I) := (1/2:ℝ) • M + (1/4:ℝ) • (M*M)
def flat (M : Sq I) : Sq (Bool × I) := fun i j => M i.2 j.2 / 2

theorem compression (M : Sq I) (i j : I) :
    cut (flat M) Prod.fst 2 (true,i) (true,j) = G M i j := by
  have e : visit (flat M) Prod.fst 0 = 0 := by simp [visit]
  rw [cut,step,step,e,mul_zero,add_zero,gate,Matrix.diagonal_mul]
  rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [gate,Matrix.mul_diagonal,flat,G,off,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul]
  simp [Matrix.mul_apply,Matrix.diagonal_apply,flat]
  simp only [mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro k _
    ring

theorem mul_smul {M : Sq I} {v : I → ℝ} {x : ℝ} :
    (x • M) *ᵥ v = x • (M *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,
    Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem eigen_step {M : Sq I} {v : I → ℝ} {x : ℝ} (h : M *ᵥ v = x • v) :
    G M *ᵥ v = g x • v := by
  rw [G,Matrix.add_mulVec,mul_smul,mul_smul,
    ←Matrix.mulVec_mulVec,h,Matrix.mulVec_smul,h]
  funext i
  simp only [g,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

theorem eigen {M : Sq I} {v : I → ℝ} {x : ℝ} (h : M *ᵥ v = x • v)
    (m : ℕ) (z : ℝ) : G^[m] (z • M) *ᵥ v = g^[m] (z*x) • v := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply,mul_smul,h,smul_smul]
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' g]
    exact eigen_step ih

def cap (w : ℝ) := min w 2
def damp (w x : ℝ) := x*(2+w*x)/(2+w)
def D (x : ℝ) := x/(1-x)^2

theorem factor {w x : ℝ} (wp : 0<w) (xn : 0≤x) :
    2 * cap (g w) * (2+w*x) * (2+w) ≤ cap w * (2+w+w*x)^2 := by
  rcases le_total w 2 with h | h
  · have cw : cap w = w := min_eq_left h
    have cg : cap (g w) = g w := min_eq_left (by
      unfold g
      nlinarith [mul_nonneg (sub_nonneg.mpr h) wp.le])
    rw [cw,cg,g]
    have p : 0 ≤ w/2 * (w*x) * ((2+w)*(2-w)+2*w*x) :=
      mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) (by positivity))
    linarith only [p]
  · have cw : cap w = 2 := min_eq_right h
    have cg : cap (g w) = 2 := min_eq_right (by
      unfold g
      nlinarith [mul_nonneg (sub_nonneg.mpr h) wp.le])
    rw [cw,cg]
    have p := add_nonneg (mul_nonneg (show 0≤2+w by positivity) (sub_nonneg.mpr h))
      (sq_nonneg (w*x))
    linarith only [p]

theorem damp_range {w x : ℝ} (wp : 0<w) (xn : 0≤x) (xl : x<1) :
    0≤damp w x ∧ damp w x<1 := by
  unfold damp
  refine ⟨by positivity,(div_lt_iff (by positivity : 0<2+w)).mpr ?_⟩
  have p := mul_pos (sub_pos.mpr xl) (show 0<2+w+w*x by positivity)
  linarith only [p]

theorem step_bound {w x : ℝ} (wp : 0<w) (xn : 0≤x) (xl : x<1) :
    2 * cap (g w) * D (damp w x) ≤ cap w * D x := by
  have e : 1-damp w x = (1-x)*(2+w+w*x)/(2+w) := by
    unfold damp
    field_simp
    ring
  have p := factor wp xn
  have xl' := sub_pos.mpr xl
  rw [D,e,damp,D]
  field_simp
  apply (div_le_div_iff (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left p
    (show 0≤x*(2+w)*(1-x)^2 by positivity)]


theorem bound_aux {w x : ℝ} (wp : 0<w) (xn : 0≤x) (xl : x<1) (m : ℕ) :
    0<g^[m] w ∧
    0≤g^[m] (w*x)/g^[m] w ∧ g^[m] (w*x)/g^[m] w<1 ∧
    2^m * cap (g^[m] w) * D (g^[m] (w*x)/g^[m] w) ≤ cap w * D x := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul,mul_div_cancel_left₀ _ wp.ne']
    exact ⟨wp,xn,xl,le_rfl⟩
  | succ m ih =>
    let a := g^[m] w
    let b := g^[m] (w*x)/a
    obtain ⟨ap,bn,bl,ih⟩ := ih
    have h : g (g^[m] (w*x))/g a = damp a b := by
      have : 0<a := ap
      dsimp only [damp,b,g]
      field_simp
    have ag : 0<g a := by
      have : 0<a := ap
      unfold g
      positivity
    have r := damp_range ap bn bl
    simp only [Function.iterate_succ_apply' g]
    change 0<g a ∧ 0≤g (g^[m] (w*x))/g a ∧ g (g^[m] (w*x))/g a<1 ∧
      2^(m+1) * cap (g a) * D (g (g^[m] (w*x))/g a) ≤ cap w * D x
    rw [h,pow_succ]
    refine ⟨ag,r.1,r.2,?_⟩
    apply le_trans _ ih
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using step_bound ap bn bl)
      (by positivity)

theorem suppression {w x : ℝ} (wp : 0<w) (xn : 0≤x) (xl : x<1) (m : ℕ)
    (large : 1≤g^[m] w) :
    g^[m] (w*x)/g^[m] w ≤ 2 * D x / 2^m := by
  obtain ⟨_,yn,yl,h⟩ := bound_aux wp xn xl m
  have lo : 1≤cap (g^[m] w) := le_min large (by norm_num)
  have up : cap w ≤ 2 := min_le_right _ _
  have dn : 0≤D x := by unfold D; positivity
  have r {y : ℝ} (y0 : 0≤y) (y1 : y<1) : y≤D y := by
    rw [D,le_div_iff (pow_pos (sub_pos.mpr y1) _)]
    exact mul_le_of_le_one_right y0 (by nlinarith)
  rw [le_div_iff (by positivity : (0:ℝ)<2^m),mul_comm _ (2^m)]
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_right up dn))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((r yn yl).trans ?_) (by positivity)
  exact le_mul_of_one_le_left (yn.trans (r yn yl)) lo

#print axioms compression
#print axioms eigen
#print axioms step_bound
#print axioms suppression
end Words153

