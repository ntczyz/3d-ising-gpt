import ContactGram137
import SquarePair136
import Mathlib.Data.Real.Sqrt

namespace SquareContact137
noncomputable section

def source (b : ℝ) := 2*b*(1+2*b)
def pairVar (b : ℝ) := 2*b*(1-b)*(1+8*b+8*b^2)
def value (b : ℝ) :=
  b^2*(1-b^2)-2*b*(1-b)*(source b)^2+(source b)^2*pairVar b-(pairVar b)^2/2
def posFactor (b : ℝ) := 128*b^4+256*b^3+160*b^2+32*b+1

/-- Four nearest pairs and two opposite pairs contribute to the local source. -/
theorem physical_inputs (a b : ℝ) (law : 2*a^2=b*(1+b)) :
    4*a^2+2*b^2=source b ∧
    SquarePair136.h b*(4*a^2+2*b^2)+8*a*b*SquarePair136.e a b=pairVar b := by
  constructor
  · unfold source
    linear_combination 2*law
  · unfold SquarePair136.h SquarePair136.e pairVar
    linear_combination (2*(1-b)*(1+6*b))*law

theorem factor (b : ℝ) :
    value b=b^2*(1-b)*(3*b-1)*posFactor b := by
  unfold value source pairVar posFactor
  ring

theorem unique_zero (b : ℝ) (hb : 0<b) (hi : b<1) :
    value b=0 ↔ 3*b=1 := by
  have hp : 0<posFactor b := by unfold posFactor; positivity
  rw [factor]
  have hn : b^2*(1-b)≠0 := mul_ne_zero (pow_ne_zero _ hb.ne') (sub_pos.mpr hi).ne'
  simp [hn,hp.ne',sub_eq_zero]

/-- Written directly in t, the sign-changing factor has the self-dual root. -/
theorem in_activity (t : ℝ) (ht : 0<t) (hi : t<1) :
    (3*(2*t^2/(1+t^4))=1) ↔ t=(1-t)/(1+t) := by
  have den : 1+t^4≠0 := by positivity
  have den' : 1+t≠0 := by positivity
  have pos : 0<1+2*t-t^2 := by nlinarith [mul_pos ht (sub_pos.mpr hi)]
  have eqn : 6*t^2-(1+t^4)=(t^2+2*t-1)*(1+2*t-t^2) := by ring
  rw [eq_div_iff den']
  constructor
  · intro h
    field_simp [den] at h
    have h' : (t^2+2*t-1)*(1+2*t-t^2)=0 := by rw [←eqn]; linarith
    have hz := (mul_eq_zero.mp h').resolve_right pos.ne'
    linarith [hz]
  · intro h
    have hz : t^2+2*t-1=0 := by nlinarith
    rw [hz,zero_mul] at eqn
    field_simp [den]
    linarith

#print axioms physical_inputs
#print axioms factor
#print axioms unique_zero
#print axioms in_activity

theorem negative_radical (a b d : ℝ) (ha : 0<a) (hb : 0≤b) (hd : 0<d)
    (hn : 2*b^2<a^2) : (-a+b*Real.sqrt 2)/d<0 := by
  have hs : (b*Real.sqrt 2)^2<a^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    linarith
  have hba : b*Real.sqrt 2<a := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0≤b*Real.sqrt 2+a by positivity)]
  exact div_neg_of_neg_of_pos (by linarith) hd

theorem wider_sign :
    (-(755269848205165124:ℝ)+533979382489490062*Real.sqrt 2)/645753531245761<0 ∧
    (-(322209792280069864517136:ℝ)+227834634613325691110224*Real.sqrt 2)/
      451447246258894081<0 := by
  constructor <;> apply negative_radical <;> norm_num

#print axioms wider_sign
end
end SquareContact137
