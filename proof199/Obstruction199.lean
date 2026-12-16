import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Obstruction199
noncomputable section

/-- y=sech(h)^2/4, q=exp(-2K). The central edge of two identical
two-leaf stars. The two polynomials use the same normalisation. -/
def den (q y : ℝ) := (1-(1-q)*(3+q)*y)^2-2*(1-q)*y*(q+(1-q)^2*y)^2
def num (q y : ℝ) := 4*q*y*(q+(1-q)^2*y)^2

theorem actual (a b q : ℝ) (ab : a+b=1) :
    let u := a*(a+q*b)^2
    let v := b*(b+q*a)^2
    den q (a*b) = u^2+v^2+2*q*u*v ∧ num q (a*b) = 4*q*u*v := by
  have j : a=1-b := by linarith
  rw [j]
  dsimp [den,num]
  constructor <;> ring

def r : ℝ := 1372/375
def s : ℝ := 28/15
def t : ℝ := 28/135
def u : ℝ := 784/14625
def v : ℝ := -4/45
def w : ℝ := 64/1755

theorem split (y : ℝ) :
    den (1/15) y = (1-r*y)*(1-s*y)*(1-t*y) ∧
    num (1/15) y = y * (u*(1-s*y)*(1-t*y)+v*(1-r*y)*(1-t*y)+w*(1-r*y)*(1-s*y)) := by
  unfold den num r s t u v w
  constructor <;> ring

theorem signs : 4>r ∧ r>s ∧ s>t ∧ t>0 ∧ u>0 ∧
    u+v= -172/4875 ∧ u+v<0 ∧ u+v+w=4/3375 := by norm_num [r,s,t,u,v,w]

/-- A second obstruction occurs even for an induced six-vertex straight path,
q=1/10. We use the reciprocal variable x=1/y. -/
def P (x : ℝ) := 100000*x^3-576000*x^2+828630*x-176418
def Q (x : ℝ) := 4000*x^2-11160*x+39204
def slope (x : ℝ) := 300000*x^2-1152000*x+828630
def c (x : ℝ) := Q x / slope x

theorem path_formula (a b : ℝ) (ab : a+b=1) :
    let q : ℝ := 1/10
    let y := a*b
    let l := a*(a*(a+q*b)+q*b*(b+q*a))
    let k := b*(b*(b+q*a)+q*a*(a+q*b))
    100000*(l^2+k^2+2*q*l*k) = 100000-576000*y+828630*y^2-176418*y^3 ∧
    100000*(4*q*l*k) = 4000*y-11160*y^2+39204*y^3 := by
  rw [show a=1-b by linarith]
  dsimp
  constructor <;> ring

theorem intervals : ∃ a b d, 4>a ∧ a>b ∧ b>d ∧ d>0 ∧
    P a=0 ∧ P b=0 ∧ P d=0 ∧ c a>0 ∧ c a+c b<0 := by
  have con : Continuous P := by
    unfold P
    exact (((continuous_const.mul (continuous_id.pow 3)).sub
      (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul continuous_id)).sub continuous_const
  obtain ⟨a,⟨al,au⟩,pa⟩ := intermediate_value_Ioo
    (show (358:ℝ)/100≤359/100 by norm_num) con.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (P (358/100)) (P (359/100)) by norm_num [P,Set.mem_Ioo])
  obtain ⟨b,⟨bl,bu⟩,pb⟩ := intermediate_value_Ioo'
    (show (191:ℝ)/100≤192/100 by norm_num) con.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (P (192/100)) (P (191/100)) by norm_num [P,Set.mem_Ioo])
  obtain ⟨d,⟨dl,du⟩,pd⟩ := intermediate_value_Ioo
    (show (0:ℝ)≤1/2 by norm_num) con.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (P 0) (P (1/2)) by norm_num [P,Set.mem_Ioo])
  have da : 0<slope a := by unfold slope; nlinarith only [al,sq_nonneg (a-358/100)]
  have db : slope b<0 := by
    unfold slope
    nlinarith only [mul_pos (sub_pos.mpr bl) (sub_pos.mpr bu),bl,bu]
  have qa : 0<Q a := by unfold Q; nlinarith only [al,sq_nonneg (a-14/10)]
  have ha : c a<1/10 := by
    rw [c,div_lt_iff da]
    unfold Q slope
    nlinarith only [al,sq_nonneg (a-358/100)]
  have hb : c b< -(1/10) := by
    rw [c,div_lt_iff_of_neg db]
    unfold Q slope
    nlinarith only [bl,bu,sq_nonneg (b-191/100)]
  exact ⟨a,b,d,by linarith,by linarith,by linarith,dl,pa,pb,pd,div_pos qa da,by linarith⟩

#print axioms actual
#print axioms split
#print axioms signs
#print axioms path_formula
#print axioms intervals
end
end Obstruction199
