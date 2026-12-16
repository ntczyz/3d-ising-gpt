import Pin192
/-! Disk to slit plane. The Schwarz--Pick inequality is left as an
explicit analytic hypothesis. All finite partition bounds are for the
original multivariate Ising polynomials, including prior plus pins. -/
namespace Sector196
open Complex Asano192 Circle192 Pin192 Finset
noncomputable section
def field (w : ℂ) := (1-w)/(1+w)

theorem disk (w : ℂ) (h : 0<w.re) :
    inside (field w) ∧ 4*field w=(1-w^2)*(1+field w)^2 := by
  have n : 1+w≠0 := by
    intro e
    have er := congrArg Complex.re e
    simp only [add_re,one_re,zero_re] at er
    linarith
  constructor
  · rw [inside,field,map_div₀,div_lt_iff (normSq_pos.mpr n)]
    simp only [normSq_apply,sub_re,one_re,sub_im,one_im,add_re,add_im]
    linarith
  · rw [field]
    field_simp
    ring

theorem aperture (w : ℂ) (r : ℝ) (pr : 0<r) (eq : normSq w=r^2)
    (angle : r≤2*w.re) :
    3*normSq (w-(r:ℂ))≤normSq (w+(r:ℂ)) ∧ 0<normSq (w+(r:ℂ)) := by
  simp only [normSq_apply,add_re,sub_re,ofReal_re,add_im,sub_im,ofReal_im] at eq ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left angle pr.le]

theorem estimate (w : ℂ) (r : ℝ) (pr : 0<r) (eq : normSq w=r^2)
    (angle : r≤2*w.re) (m : ℂ) (a : ℝ) (ha : 0≤a) (ua : a≤1)
    (schwarz : normSq (m-(a:ℂ))*normSq (w+(r:ℂ)) ≤
      normSq (m+(a:ℂ))*normSq (w-(r:ℂ))) :
    normSq m≤16 := by
  obtain ⟨g,p⟩ := aperture w r pr eq angle
  have h : 3*normSq (m-(a:ℂ))≤normSq (m+(a:ℂ)) := by
    apply le_of_mul_le_mul_right _ p
    linarith only [schwarz,mul_le_mul_of_nonneg_left g (normSq_nonneg (m+(a:ℂ)))]
  simp only [normSq_apply,sub_re,ofReal_re,sub_im,ofReal_im,add_re,add_im] at h ⊢
  nlinarith [sq_nonneg (m.re-4*a),sq_nonneg m.im]

theorem real_part {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (a b : E → V) (q : E → ℝ) (F : Finset E) (simple : ∀ i∈F,a i≠b i)
    (p : ∀ i∈F,0≤q i) (k : ∀ i∈F,q i≤1)
    (w : ℂ) (h : 0<w.re) (J : Finset V) (i : V) :
    0 < (2*ratio a b q F (fun x => if x∈J then 0 else field w) i-1).re := by
  have insideAll : ∀ x : V,inside (if x∈J then 0 else field w) := by
    intro x
    split
    · simp [inside]
    · exact (disk w h).1
  have ph := Pin192.physical a b q F simple p k _ insideAll i
  rw [two_mul,sub_re,one_re,add_re]
  linarith

#print axioms disk
#print axioms aperture
#print axioms estimate
#print axioms real_part
end
end Sector196
