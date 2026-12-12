import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Strip171
-- A symmetric matrix with entries [l,r; r,d].
structure Sym where
  l : ℝ
  r : ℝ
  d : ℝ

def step (a b c : ℝ) (x : Sym) : Sym :=
  ⟨a*x.l+b*x.r,a*x.r+b*x.d,b*x.r+c*x.d⟩

def power (a b c : ℝ) : ℕ → Sym
  | 0 => ⟨1,0,1⟩
  | n+1 => step a b c (power a b c n)

def invt (a b c : ℝ) (x : Sym) := (a-c)*x.r=b*(x.l-x.d)
def cross (x y : Sym) := x.l*y.d+2*x.r*y.r+x.d*y.l
def wedge (x y : Sym) := x.l*y.d-x.d*y.l

theorem comm (a b c : ℝ) (n : ℕ) : invt a b c (power a b c n) := by
  induction n with
  | zero => simp [invt,power]
  | succ n h =>
    rw [power]
    unfold invt at h
    simp only [invt,step]
    linear_combination a*h

theorem det_step (a b c : ℝ) (x y : Sym) (h : invt a b c x) (j : invt a b c y) :
    wedge (step a b c x) (step a b c y)=(a*c-b^2)*wedge x y := by
  unfold invt at h j
  simp only [step,wedge]
  linear_combination b*(x.l*j-y.l*h) + c*(x.r*j-y.r*h)

theorem delta (a b c : ℝ) (x y : Sym) (h : invt a b c x) (j : invt a b c y) :
    cross (step a b c x) y-cross x (step a b c y)=(a-c)*wedge x y := by
  unfold invt at h j
  simp only [step,wedge,cross]
  linear_combination y.r*h-x.r*j

theorem drop (a b c : ℝ) (r k : ℕ) :
    wedge (power a b c (r+k)) (power a b c k)=
      (a*c-b^2)^k*((power a b c r).l-(power a b c r).d) := by
  induction k with
  | zero => simp [power,wedge]
  | succ k ih =>
    rw [Nat.add_succ,power,power,det_step a b c _ _ (comm _ _ _ _) (comm _ _ _ _),ih,pow_succ]
    ring

theorem gap (a b c : ℝ) (r k : ℕ) :
    cross (power a b c (r+k+1)) (power a b c k)-
      cross (power a b c (r+k)) (power a b c (k+1))=
      (a-c)*((a*c-b^2)^k*((power a b c r).l-(power a b c r).d)) := by
  rw [power,power,delta a b c _ _ (comm _ _ _ _) (comm _ _ _ _),drop]

theorem sign (a b c : ℝ) (ha : c<a) (hb : 0<b) (hc : 0<c) (n : ℕ) :
    0<(power a b c n).d ∧ 0≤(power a b c n).r ∧ (power a b c n).d≤(power a b c n).l := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    obtain ⟨d,r,x⟩ := ih
    have : 0<a := lt_trans hc ha
    simp only [power,step]
    refine ⟨by positivity,by positivity,?_⟩
    linarith [mul_le_mul_of_nonneg_left x this.le,mul_lt_mul_of_pos_right ha d]

theorem strict (a b c : ℝ) (ha : c<a) (hb : 0<b) (hc : 0<c)
    (hd : b^2<a*c) (r k : ℕ) :
    cross (power a b c (r+1+k)) (power a b c (k+1)) <
      cross (power a b c (r+1+k+1)) (power a b c k) := by
  obtain ⟨d,_,x⟩ := sign a b c ha hb hc r
  have e : (power a b c (r+1)).d<(power a b c (r+1)).l := by
    simp only [power,step]
    linarith [mul_le_mul_of_nonneg_left x (lt_trans hc ha).le,mul_lt_mul_of_pos_right ha d]
  rw [←sub_pos,gap]
  exact mul_pos (sub_pos.mpr ha) (mul_pos (pow_pos (sub_pos.mpr hd) _) (sub_pos.mpr e))

#print axioms comm
#print axioms gap
#print axioms strict
end Strip171
