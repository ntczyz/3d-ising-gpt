import Window222
set_option autoImplicit false
namespace Rays222
open Real

def good (f : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, 0<a ∧ 0≤b ∧ 0≤c ∧ 0<d ∧ b*c<a*d ∧
  ∀x,0<x→f x=(a*x+b)/(c*x+d)

theorem star : good id :=
  ⟨1,0,0,1,by norm_num,le_rfl,le_rfl,by norm_num,by norm_num,by intros;simp⟩

variable {f : ℝ → ℝ} {v w x y : ℝ}

theorem good.pos (u : good f) (h : 0<x) : 0<f x := by
  obtain ⟨a,b,c,d,A,B,C,D,_,m⟩ := u
  rw [m x h]
  positivity

theorem stepPos (k : 0<v) (h : 0<x) : 0<step v x := by unfold step;positivity

theorem attach (u : good f) (b : 0<w) (k : 0<v) (d : v<1) :
    good (fun z=>f (step v (w*z))) := by
  obtain ⟨A,B,C,D,h,i,j,l,p,m⟩ := u
  refine ⟨(A+B*v)*w,A*v+B,(C+D*v)*w,C*v+D,by positivity,by positivity,by positivity,
    by positivity,?_,?_⟩
  · have q : 0<1-v^2 := by nlinarith
    linarith only [mul_pos (mul_pos (sub_pos.mpr p) q) b]
  intro z gz
  have y := stepPos k (mul_pos b gz)
  dsimp only
  rw [m _ y,div_eq_div_iff (by positivity) (by positivity)]
  unfold step
  field_simp [show (1+v*(w*z))≠0 by positivity]
  ring

theorem flip (u : good f) : good (fun z=> (f (z⁻¹))⁻¹) := by
  obtain ⟨A,B,C,D,h,i,j,l,p,m⟩ := u
  refine ⟨D,C,B,A,l,j,i,h,by linarith,?_⟩
  intro z gz
  dsimp only
  rw [m _ (by positivity),inv_div,div_eq_div_iff (by positivity) (by positivity)]
  field_simp [gz.ne']
  ring

theorem ratio {a b c d : ℝ} (A : 0<a) (B : 0≤b) (C : 0≤c) (D : 0<d)
    (m : ∀ z, 0<z → f z=(a*z+b)/(c*z+d)) (hx : 0<x) (hy : 0<y) :
    (f y/f x - 1)*((c*y+d)*(a*x+b))=(a*d-b*c)*(y-x) := by
  rw [m x hx,m y hy,div_div_div_comm]
  field_simp [show c*y+d≠0 by positivity,show a*x+b≠0 by positivity]
  ring

theorem strictLog (u : good f) (hx : 0<x) (hy : x<y) : log (f x)<log (f y) := by
  have k := u.pos hx
  apply log_lt_log k
  rw [←one_lt_div k]
  obtain ⟨a,b,c,d,A,B,C,D,p,m⟩ := u
  have t := hx.trans hy
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (show 0≤(c*y+d)*(a*x+b) by positivity)
  rw [ratio A B C D m hx t]
  exact mul_pos (sub_pos.mpr p) (sub_pos.mpr hy)

#print axioms star
#print axioms good.pos
#print axioms stepPos
#print axioms attach
#print axioms flip
#print axioms ratio
#print axioms strictLog
end Rays222
