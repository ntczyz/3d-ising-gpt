import Odds223
set_option autoImplicit false
namespace Field223

noncomputable def blend (a U V H : ℝ) := (a*U+V)/(1+a) + a/(1+a)^2*H^2

theorem rescale (a b U V W T H G x : ℝ) (i : 0<a) (j : 0<b) :
    (1+a)*(blend b W T (x+G)-blend a U V (x+H))=
      residual a b U V W T+mass a b*(x+G)^2-win a*(x+H)^2 := by
  have m : rise a (1/b)=(1+a)*b/(1+b) := by
    unfold rise
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  unfold residual
  rw [m]
  unfold blend mass rise win
  field_simp
  ring

theorem scaledOdds (u w a b : ℝ) (p : 1≤a) (q : 0<b) (f : 0<w) (j : 1≤u)
    (k : w≤u) (l : 1≤u*w) :
    a≤a*u^2 ∧ a*(b*w^2)≤b*(a*u^2) ∧ a*b≤(a*u^2)*(b*w^2) := by
  have e := zero_lt_one.trans_le p
  refine ⟨le_mul_of_one_le_right e.le (by nlinarith),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (mul_self_le_mul_self f.le k) (mul_pos e q).le]
  · have g : 1≤(u*w)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left g (mul_pos e q).le]

theorem transition (a b u w U V W T G H : ℝ) (p : 1≤a) (q : 0<b) (f : 0<w)
    (j : 1≤u) (k : w≤u) (l : 1≤u*w) (m : U≤W) (g : U≤T)
    (x : ∀ y,blend a U V (y+H)≤blend b W T (y+G)) (z : ℝ) :
    blend (a*u^2) U V (z+H)≤blend (b*w^2) W T (z+G) := by
  have i := zero_lt_one.trans_le p
  have M : 0<mass a b := by unfold mass;positivity
  have N : 0<win a := by unfold win;positivity
  have old : test (residual a b U V W T) (mass a b) (win a) G H := by
    intro y
    rw [←rescale _ _ _ _ _ _ _ _ _ i q]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (x y))
  have B := (bounds old M N).2.1
  rw [factor i q] at B
  obtain ⟨a1,a2⟩ := positiveOdds p q B
  obtain ⟨s,r,pair⟩ := scaledOdds _ _ _ _ p q f j k l
  have l1 := i.trans_le s
  have l2 : 0<b*w^2 := by positivity
  obtain ⟨o,l3,l4⟩ := grow i q l2 s a1 a2 r pair
  have h : residual a b U V W T≤residual (a*u^2) (b*w^2) U V W T :=
    sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_right l4 (sub_nonneg.mpr m))
      (mul_le_mul_of_nonneg_right l3 (sub_nonneg.mpr g))) _
  rw [←factor i q,←factor l1 l2] at o
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_left (show 0<1+a*u^2 by positivity)).mp
  rw [rescale _ _ _ _ _ _ _ _ _ l1 l2]
  exact carry M N (by unfold mass;positivity) (by unfold win;positivity) h o old z

theorem growZ (a b c d u w : ℝ) (j : 0<a) (k : c≤a) (l : d≤a) (g : c+d≤a+b)
    (p : 0<w) (q : w≤u) (r : 1≤u*w) : w*c+d/w≤u*a+b/u := by
  have i := p.trans_le q
  apply (mul_le_mul_right (mul_pos i p)).mp
  rw [add_mul,add_mul,mul_comm u w,←mul_assoc (d/w),div_mul_cancel₀ _ p.ne',
    mul_comm w u,←mul_assoc (b/u),div_mul_cancel₀ _ i.ne']
  linarith only [mul_le_mul_of_nonneg_right g p.le,
    mul_le_mul_of_nonneg_right k (mul_nonneg (sub_nonneg.mpr r) p.le),
    mul_le_mul_of_nonneg_right l (sub_nonneg.mpr q),
    mul_nonneg j.le (mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr q))]

#print axioms rescale
#print axioms scaledOdds
#print axioms transition
#print axioms growZ
end Field223
