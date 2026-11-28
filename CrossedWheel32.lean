import Crossing32
import Mathlib.Data.Real.Sqrt
namespace CrossedWheel32
open Crossing32
def n (t : ℝ) := (2)*t^2+(8)*t^4+(76)*t^6+(406)*t^8+(1612)*t^10+(5144)*t^12+(11408)*t^14+(17604)*t^16+(16978)*t^18+(9264)*t^20+(2676)*t^22+(342)*t^24+(16)*t^26
def o (t : ℝ) := (1)*t^2+(9)*t^4+(88)*t^6+(369)*t^8+(1667)*t^10+(5042)*t^12+(11632)*t^14+(17290)*t^16+(17215)*t^18+(9189)*t^20+(2664)*t^22+(357)*t^24+(13)*t^26
def f (t : ℝ) := (7)*t^4+(50)*t^6+(407)*t^8+(1720)*t^10+(5134)*t^12+(11276)*t^14+(17702)*t^16+(16888)*t^18+(9227)*t^20+(2834)*t^22+(291)*t^24
def allSame (t : ℝ) := (1)*t^0+(10)*t^2+(77)*t^4+(608)*t^6+(3171)*t^8+(13142)*t^10+(40703)*t^12+(91808)*t^14+(140383)*t^16+(136070)*t^18+(74035)*t^20+(21408)*t^22+(2749)*t^24+(122)*t^26+(1)*t^28
def oneDiff (t : ℝ) := (1)*t^0+(13)*t^4+(28)*t^6+(-5)*t^8+(-80)*t^10+(-225)*t^12+(360)*t^14+(-17)*t^16+(-48)*t^18+(147)*t^20+(-292)*t^22+(85)*t^24+(32)*t^26+(1)*t^28
def adjSigns (t : ℝ) := (1)*t^0+(-2)*t^2+(9)*t^4+(-48)*t^6+(71)*t^8+(26)*t^10+(-41)*t^12+(-352)*t^14+(807)*t^16+(-702)*t^18+(223)*t^20+(48)*t^22+(-47)*t^24+(6)*t^26+(1)*t^28
def alternating (t : ℝ) := (1)*t^0+(-6)*t^2+(13)*t^4+(-77)*t^8+(246)*t^10+(-449)*t^12+(544)*t^14+(-449)*t^16+(246)*t^18+(-77)*t^20+(13)*t^24+(-6)*t^26+(1)*t^28
def cert (t : ℝ) := (1)*t^0+(16)*t^2+(205)*t^4+(2024)*t^6+(17035)*t^8+(119216)*t^10+(703268)*t^12+(3542072)*t^14+(15426180)*t^16+(58917944)*t^18+(199874168)*t^20+(608973488)*t^22+(1679111580)*t^24+(4202284848)*t^26+(9527089236)*t^28+(19483923768)*t^30+(35818321966)*t^32+(59097697944)*t^34+(87447094618)*t^36+(115954265152)*t^38+(137746604394)*t^40+(146764769744)*t^42+(140306420268)*t^44+(119983883688)*t^46+(91254190740)*t^48+(61486137000)*t^50+(36479307952)*t^52+(18820684560)*t^54+(8308226476)*t^56+(3078512976)*t^58+(928194012)*t^60+(216295656)*t^62+(36544185)*t^64+(4180600)*t^66+(298801)*t^68+(11800)*t^70+(195)*t^72
theorem undo_legs (t : ℝ) : t^2*n t=polyA t ∧ t^2*o t=polyB t ∧ t^4*f t=polyF t := by
  unfold n o f polyA polyB polyF
  constructor
  · ring
  constructor <;> ring
theorem configurations (t : ℝ) :
    allSame t=polyZ t+4*n t+2*o t+f t ∧ oneDiff t=polyZ t-f t ∧
    adjSigns t=polyZ t-2*o t+f t ∧ alternating t=polyZ t-4*n t+2*o t+f t := by
  unfold allSame oneDiff adjSigns alternating polyZ n o f
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring
theorem discriminant (t : ℝ) :
    (oneDiff t)^4-allSame t*alternating t*(adjSigns t)^2 =
    16*t^4*(1-t^2)^16*cert t := by
  unfold allSame oneDiff adjSigns alternating cert
  ring
theorem strict_discriminant (t : ℝ) (ht : 0<t) (hu : t<1) :
    0<(oneDiff t)^4-allSame t*alternating t*(adjSigns t)^2 := by
  rw [discriminant]
  have h : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0<1+t by linarith)]
  unfold cert
  positivity
-- g is a positive normalization, h = cosh(2H), v=exp(2D), r=exp(4J).
theorem reconstruct (A B C D : ℝ) (ha : 0<A) (hb : 0<B) (hc : 0<C) (hd : 0<D)
    (pos : 0<B^4-A*D*C^2) :
    ∃ g h v r : ℝ, 0<g ∧ 1<h ∧ 0<v ∧ 0<r ∧
      A=g*r*v*(2*h^2-1) ∧ B=g*h ∧ C=g/v ∧ D=g*v/r := by
  let s := Real.sqrt (B^4-A*D*C^2)
  have hs : 0<s := Real.sqrt_pos.2 pos
  have hs2 : s^2=B^4-A*D*C^2 := Real.sq_sqrt pos.le
  have hprod : 0<A*D*C^2 := by positivity
  have sm : s<B^2 := by
    by_contra! hn
    have ht := mul_self_le_mul_self (sq_nonneg B) hn
    nlinarith
  let g := Real.sqrt (B^2-s)
  have hg : 0<g := Real.sqrt_pos.2 (sub_pos.mpr sm)
  have hg2 : g^2=B^2-s := Real.sq_sqrt (sub_nonneg.mpr sm.le)
  have gb : g<B := by nlinarith
  have eq : A*D*C^2 = g^2*(2*B^2-g^2) := by rw [hg2]; linarith only [hs2]
  refine ⟨g,B/g,g/C,g^2/(D*C),hg,(one_lt_div hg).mpr gb,div_pos hg hc,
    div_pos (sq_pos_of_pos hg) (mul_pos hd hc),?_,?_,?_,?_⟩
  · field_simp [hg.ne',hc.ne',hd.ne']
    linear_combination (norm := ring_nf) g^2 * eq
  · field_simp
  · field_simp
  · field_simp; ring
theorem pos_allSame (t : ℝ) (ht : 0<t) (hu : t<1) : 0<allSame t := by
  have eq : allSame t=1*(t^2)^0*(1-t^2)^14+24*(t^2)^1*(1-t^2)^13+298*(t^2)^2*(1-t^2)^12+2676*(t^2)^3*(1-t^2)^11+18802*(t^2)^4*(1-t^2)^10+104384*(t^2)^5*(1-t^2)^9+455984*(t^2)^6*(1-t^2)^8+1553280*(t^2)^7*(1-t^2)^7+4064768*(t^2)^8*(1-t^2)^6+7997440*(t^2)^9*(1-t^2)^5+11491328*(t^2)^10*(1-t^2)^4+11583488*(t^2)^11*(1-t^2)^3+7700480*(t^2)^12*(1-t^2)^2+3014656*(t^2)^13*(1-t^2)^1+524288*(t^2)^14*(1-t^2)^0 := by unfold allSame; ring
  have h : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0<1+t by linarith)]
  rw [eq]
  positivity
theorem pos_oneDiff (t : ℝ) (ht : 0<t) (hu : t<1) : 0<oneDiff t := by
  have eq : oneDiff t=1*(t^2)^0*(1-t^2)^14+14*(t^2)^1*(1-t^2)^13+104*(t^2)^2*(1-t^2)^12+548*(t^2)^3*(1-t^2)^11+2162*(t^2)^4*(1-t^2)^10+6272*(t^2)^5*(1-t^2)^9+12888*(t^2)^6*(1-t^2)^8+18048*(t^2)^7*(1-t^2)^7+16384*(t^2)^8*(1-t^2)^6+8704*(t^2)^9*(1-t^2)^5+2048*(t^2)^10*(1-t^2)^4 := by unfold oneDiff; ring
  have h : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0<1+t by linarith)]
  rw [eq]
  positivity
theorem pos_adjSigns (t : ℝ) (ht : 0<t) (hu : t<1) : 0<adjSigns t := by
  have eq : adjSigns t=1*(t^2)^0*(1-t^2)^14+12*(t^2)^1*(1-t^2)^13+74*(t^2)^2*(1-t^2)^12+268*(t^2)^3*(1-t^2)^11+566*(t^2)^4*(1-t^2)^10+648*(t^2)^5*(1-t^2)^9+352*(t^2)^6*(1-t^2)^8+64*(t^2)^7*(1-t^2)^7 := by unfold adjSigns; ring
  have h : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0<1+t by linarith)]
  rw [eq]
  positivity
theorem pos_alternating (t : ℝ) (ht : 0<t) (hu : t<1) : 0<alternating t := by
  have eq : alternating t=1*(t^2)^0*(1-t^2)^14+8*(t^2)^1*(1-t^2)^13+26*(t^2)^2*(1-t^2)^12+52*(t^2)^3*(1-t^2)^11+66*(t^2)^4*(1-t^2)^10+48*(t^2)^5*(1-t^2)^9+16*(t^2)^6*(1-t^2)^8 := by unfold alternating; ring
  have h : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0<1+t by linarith)]
  rw [eq]
  positivity
theorem exact_crossed_wheel (t : ℝ) (h : 0<t) (hu : t<1) :
    ∃ g k v r : ℝ, 0<g ∧ 1<k ∧ 0<v ∧ 0<r ∧
    allSame t=g*r*v*(2*k^2-1) ∧ oneDiff t=g*k ∧ adjSigns t=g/v ∧ alternating t=g*v/r :=
  reconstruct _ _ _ _ (pos_allSame t h hu) (pos_oneDiff t h hu)
    (pos_adjSigns t h hu) (pos_alternating t h hu) (strict_discriminant t h hu)
end CrossedWheel32

