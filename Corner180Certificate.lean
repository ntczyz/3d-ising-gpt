import Corner180Slope
namespace Corner180
open Real Speed178
noncomputable section

def F (C : ℝ → ℝ) (u : ℝ) := 2*log (C u)-2*log (1-u^2)
def g (C : ℝ → ℝ) (x : ℝ) := F C (exp x)
def W (C : ℝ → ℝ) (t : ℝ) := U t / C t ^ 2
def run (D : ℝ → ℝ) (t : ℝ) := steps (start t (D t)) (g D)

structure Local (C D : ℝ → ℝ) (k : ℝ) : Prop where
  size : 0<k
  min : ∀ t, 0<t → t<1 → 1 ≤ D t
  cmp : ∀ t, 0<t → t<1 → D t ≤ C t
  seam : ∀ t, 0<t → t<1 → log (C t)-log (D t)≤3*t/k

theorem tile {n k A B box t : ℝ} (np : 0<n) (kp : 0<k) (tp : 0<t)
    (internal : box ≤ B) (seam : n*(A-box)≤(3*n/k)*log (1+t)) :
    A-B ≤ 3*t/k := by
  have l := Real.log_le_sub_one_of_pos (show 0<1+t by positivity)
  apply le_of_mul_le_mul_left _ np
  calc
    _ ≤ n*(A-box) := mul_le_mul_of_nonneg_left (by linarith) np.le
    _ ≤ _ := seam
    _ ≤ (3*n/k)*t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem logW {t : ℝ} (p : 0<t) (h : t<1) {C : ℝ → ℝ} (c : 0<C t) :
    log (W C t) = log t - F C t := by
  have v : 0<1-t^2 := by nlinarith
  unfold W U F
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul p.ne' (by positivity),
    Real.log_pow,Real.log_pow]
  norm_num
  ring

theorem solves {t x : ℝ} {C : ℝ → ℝ} (p : 0<t) (h : t<1)
    (ct : 0<C t) (cx : 0<C (exp x)) (b : x≤cap)
    (e : x=start t (C t)+g C x) : W C (exp x) = W C t ^ 8 := by
  have z := small_exp b
  have q := Real.exp_pos x
  have ux : 0<U (exp x) := mul_pos q (pow_pos (by nlinarith) _)
  have ut : 0<U t := mul_pos p (pow_pos (by nlinarith) _)
  apply (Real.log_injOn_pos (show W C (exp x) ∈ Set.Ioi 0 from
    div_pos ux (by positivity)) (show W C t ^ 8 ∈ Set.Ioi 0 from
      pow_pos (div_pos ut (by positivity)) _))
  rw [logW q (by linarith) cx,Real.log_exp]
  change _ = start t (C t)
  unfold g at e
  linarith only [e]

theorem certified {C D : ℝ → ℝ} {t k : ℝ} (p : 0<t) (h : t<1)
    (ctrl : Control (g C)) (past : Local C D k) :
    ∃ x≤cap, W C (exp x) = W C t ^ 8 ∧
      ∀ n : ℕ, run D t n ≤ cap ∧
        run D t n-x ≤ (128/127)*(48*t/k) ∧
        x-run D t n ≤ (128/127)*(6/1024/k)+(1/128)^(n+1) := by
  have tp := past.min t p h
  have tc := tp.trans (past.cmp t p h)
  obtain ⟨x,⟨hx,he⟩,_⟩ := fixed ctrl (start_bound p h tc)
  have z := small_exp hx
  have z1 : exp x<1 := by linarith
  have q := Real.exp_pos x
  have cz := (past.min _ q z1).trans (past.cmp _ q z1)
  refine ⟨x,hx,solves p h (by linarith) (by linarith) hx he,?_⟩
  obtain ⟨lo,hi⟩ := start_error p h (show 0<D t by linarith) (show 0<C t by linarith)
    (Real.log_le_log (by linarith) (past.cmp t p h)) (past.seam t p h)
  have kp := past.size
  intro n
  refine error ctrl hx he (start_bound p h tp) lo (hi.trans_eq (by ring)) (by positivity) ?_ n
  intro y hy
  have y0 := Real.exp_pos y
  have y2 := small_exp hy
  have y1 : exp y<1 := by linarith
  have d := past.min _ y0 y1
  have u := Real.log_le_log (show 0<D (exp y) by linarith) (past.cmp _ y0 y1)
  have w := (past.seam _ y0 y1).trans
    (div_le_div_of_nonneg_right (show 3*exp y≤3/1024 by linarith) kp.le)
  unfold g F
  constructor
  · linarith only [u]
  · rw [show (6:ℝ)/1024/k=2*(3/1024/k) by ring]
    linarith only [w]

#print axioms tile
#print axioms logW
#print axioms solves
#print axioms certified
end
end Corner180
