import Header221
set_option autoImplicit false
namespace Interval221
open Set
noncomputable def advance (c a x : ℝ) := P a (c*x)

theorem continuousStep (c a L R : ℝ) (u : 0≤c) (v : 0≤a) (l : 0≤L) :
    ContinuousOn (advance c a) (Icc L R) := by
  have h : ContinuousOn (fun x : ℝ=>c*x) (Icc L R) := continuousOn_const.mul continuousOn_id
  apply (continuousOn_const.add h).div (continuousOn_const.add (continuousOn_const.mul h))
  intro x j
  have x0 := le_trans l j.1
  positivity

theorem onUnit (a c x : ℝ) (u : 0≤c) (v : c≤1/2)
    (s : a ∈ Icc (0:ℝ) (1/2)) (p : x ∈ Icc (0:ℝ) 1) : advance c a x ∈ Icc (0:ℝ) 1 := by
  have w : c*x≤1 := le_trans (mul_le_of_le_one_right u p.2) (by linarith)
  have q := P_range _ _ s.1 (by linarith [s.2]) (mul_nonneg u p.1) w
  exact ⟨q.1,q.2.1⟩

theorem fixed (c a : ℝ) (u : 0≤c) (v : c≤1/2) (h : 0≤a) (k : a≤1/2) :
    ∃x∈Icc (0:ℝ) 1, advance c a x=x := by
  have f : ContinuousOn (fun x=>x-advance c a x) (Icc (0:ℝ) 1) :=
    continuousOn_id.sub (continuousStep _ _ _ _ u h le_rfl)
  have y := (onUnit _ _ 0 u v ⟨h,k⟩ ⟨le_rfl,zero_le_one⟩).1
  have z := (onUnit _ _ 1 u v ⟨h,k⟩ ⟨zero_le_one,le_rfl⟩).2
  have q : (0:ℝ)∈Icc (0-advance c a 0) (1-advance c a 1) :=
    ⟨sub_nonpos.mpr y,sub_nonneg.mpr z⟩
  obtain ⟨x,p,e⟩ := intermediate_value_Icc zero_le_one f q
  exact ⟨x,p,(sub_eq_zero.mp e).symm⟩

theorem shrink (c a x y : ℝ) (p : 0≤c) (q : c≤1/2) (u : a∈Icc (0:ℝ) (1/2))
    (x0 : x∈Icc (0:ℝ) 1) (y0 : y∈Icc (0:ℝ) 1) :
    |advance c a x-advance c a y|≤c*|x-y| := by
  have z : c≤1 := by linarith
  have l := le_trans (mul_le_of_le_one_right p x0.2) z
  have r := le_trans (mul_le_of_le_one_right p y0.2) z
  have j := P_contraction _ _ _ (mul_nonneg p x0.1) l (mul_nonneg p y0.1) r
    u.1 (by linarith [u.2])
  rw [←mul_sub,abs_mul,abs_of_nonneg p] at j
  unfold advance
  rw [P_comm a (c*x),P_comm a (c*y)]
  exact j

theorem monotoneStep (c a x y : ℝ) (u : 0<c) (v : c≤1/2) (h : 0≤a) (k : a≤1/2)
    (l : 0≤x) (j : x≤y) (r : y≤1) : c*(y-x)/3≤advance c a y-advance c a x := by
  have w := le_trans (mul_le_of_le_one_right u.le r) (show c≤1 by linarith)
  have z := (step _ _ _ (mul_nonneg u.le l) (mul_le_mul_of_nonneg_left j u.le) w h k).1
  unfold advance
  rw [mul_sub,P_comm a (c*x),P_comm a (c*y)]
  exact z

#print axioms continuousStep
#print axioms onUnit
#print axioms fixed
#print axioms shrink
#print axioms monotoneStep
end Interval221
