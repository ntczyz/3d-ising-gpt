"""Transport our round 148 formal calculus to a valued coefficient ring."""
from pathlib import Path
import re
gr=Path('Growth148.lean').read_text(encoding='utf8')
part=gr[gr.index('def bounded'):gr.index('/-- A nonzero polynomial')]
part=part.replace('Relation I','Relation R I').replace('Series','(PowerSeries R)').replace('Power(PowerSeries R)','PowerSeries')
part=part.replace('coeff ℝ','coeff R')
part=re.sub(r'\|coeff R ([^\n|]+)\|',r'v.w (coeff R \1)',part)
part=part.replace('|∑ i, coeff R d (grad f p i)*coeff R n (f i)|','v.w (∑ i, coeff R d (grad f p i)*coeff R n (f i))')
part=part.replace('bounded','bounded v').replace('controlled','controlled v').replace('jetBound','jetBound v')
for n in ('bounded','controlled','jetBound'):
    part=part.replace('def '+n+' v','def '+n+' (v : Gauge R)')
part=part.replace('bounded v p ∧ bounded v q','bounded v p ∧ bounded v q')
part=part.replace('v : ℕ →','u : ℕ →').replace('{v w :','{u w :').replace('v N','u N').replace(' a v)',' a u)')
part=part.replace('abs_add','v.add').replace('abs_sum_le_sum_abs','v.sum').replace('abs_mul','v.mul').replace('abs_nonneg','v.pos').replace('abs_zero','v.zero').replace('congrArg abs','congrArg v.w').replace('abs_neg','v.neg')
part=part.replace('theorem control_sum','variable {v : Gauge R}\n\ntheorem control_sum')
part=part.replace('theorem remainder','theorem remainder').replace('bounded v v','bounded v')
part=part.replace('def tail','def tail')
head="""import Growth148
import Mathlib.Algebra.Polynomial.Derivative

/- Multiplicative size on the coefficient ring. The application uses the
   exponential of pole order in temperature, with size zero for zero. -/
namespace Temp186
open MovingPole148 PowerSeries Finset Growth148
open scoped BigOperators
noncomputable section

structure Gauge (R : Type*) [CommRing R] where
  w : R → ℝ
  pos : ∀ r, 0 ≤ w r
  zero : w 0 = 0
  one : w 1 = 1
  neg : ∀ r, w (-r) = w r
  mul : ∀ r s, w (r*s) = w r * w s
  add : ∀ r s, w (r+s) ≤ w r + w s

variable {R I : Type*} [CommRing R] {a : ℕ → ℝ}

theorem Gauge.sum (v : Gauge R) {J : Type*} (f : J → R) (s : Finset J) :
    v.w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v.w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (v.add _ _).trans (add_le_add le_rfl ih)

abbrev Relation (R I : Type*) [CommRing R] := Expr (PowerSeries R) I

"""
foot="""
#print axioms cut_coeff
#print axioms remainder
#print axioms obstruction
end
end Temp186
"""
assert Path('Shell186Valued.lean').read_text(encoding='utf8') == head+part+foot
print('Checked formal transport from Growth148 to Shell186Valued.')

