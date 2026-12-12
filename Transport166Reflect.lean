import Gate165Walsh
import Mathlib.Tactic.FinCases
open Gate165 Finset
open scoped BigOperators
noncomputable section
namespace Transport166

def joined (neg : Bool) (t : ℝ) : Cube :=
  let u := if neg then -t else t
  bond 4 7 u (bond 0 3 u (cut t))

def perm (d : Bool) (i : Port) : Port :=
  if d then
    if i=1 then 3 else if i=3 then 1 else if i=4 then 6 else if i=6 then 4 else i
  else
    if i=0 then 2 else if i=2 then 0 else if i=5 then 7 else if i=7 then 5 else i

def pin (d : Bool) : Port := if d then 0 else 3
def other (d : Bool) : Port := if d then 7 else 4

theorem invol (d : Bool) : Function.Involutive (perm d) := by
  cases d <;> intro i <;> fin_cases i <;> decide

def turnPair (d neg : Bool) (x : State Port) :=
  if neg then jump (pin d) (other d) x else x

def imageSpin (d neg : Bool) (x : State Port) := (turnPair d neg x) ∘ perm d

theorem image_bij (d neg : Bool) : Function.Bijective (imageSpin d neg) := by
  have t : Function.Involutive (turnPair d neg) := by
    intro y
    cases neg
    · rfl
    · simp only [turnPair,if_true,jump,jump_a,undo]
      rw [commute (pin d) (other d),undo,undo]
  have s : Function.Involutive (fun y : State Port => y ∘ perm d) :=
    fun y => funext (fun i => congrArg y (invol d i))
  exact s.bijective.comp t.bijective

theorem spin_not (x : Bool) : spin (!x) = -spin x := by
  cases x <;> simp [spin]

set_option maxHeartbeats 1000000 in
theorem dual (t : ℝ) (d neg : Bool) (y : State Port) :
    walsh (joined neg t) (imageSpin d neg y) = walsh (joined neg t) y := by
  simp only [joined,cut,vertical,walsh_bond,walsh_vac]
  cases d <;> cases neg <;>
    simp (config := {decide := true}) [imageSpin,turnPair,jump,turn,perm,pin,other,spin_not,
      mul_neg,neg_mul,mul_comm (spin (y 3)) (spin (y 2)),
      mul_comm (spin (y 2)) (spin (y 1)),mul_comm (spin (y 1)) (spin (y 0)),
      mul_comm (spin (y 7)) (spin (y 6)),mul_comm (spin (y 6)) (spin (y 5)),
      mul_comm (spin (y 5)) (spin (y 4))]
  all_goals
    generalize 1+t*(spin (y 0)*spin (y 1)) = e01
    generalize 1+t*(spin (y 1)*spin (y 2)) = e12
    generalize 1+t*(spin (y 2)*spin (y 3)) = e23
    generalize 1+t*(spin (y 4)*spin (y 5)) = e45
    generalize 1+t*(spin (y 5)*spin (y 6)) = e56
    generalize 1+t*(spin (y 6)*spin (y 7)) = e67
    generalize 1+t*(spin (y 0)*spin (y 7)) = e07
    generalize 1+t*(spin (y 1)*spin (y 6)) = e16
    generalize 1+t*(spin (y 2)*spin (y 5)) = e25
    generalize 1+t*(spin (y 3)*spin (y 4)) = e34
    ac_rfl

def scale (d neg : Bool) (x : State Port) :=
  if neg then spin (x (pin d))*spin (x (other d)) else 1

theorem chi_move (d neg : Bool) (x y : State Port) :
    chi (x ∘ perm d) (imageSpin d neg y) = scale d neg x * chi x y := by
  have r (z : State Port) : chi (x ∘ perm d) (z ∘ perm d)=chi x z := by
    simp only [chi,sign,occupied,prod_filter,Function.comp_apply]
    exact Equiv.prod_comp (Equiv.ofBijective _ (invol d).bijective)
      (fun i => if z i then spin (x i) else 1)
  rw [imageSpin,r,scale,turnPair]
  split
  · rw [chi_sym,chi_jump,chi_sym y x]
  · simp

theorem generic_inverse (f : Cube) (x : State Port) :
    (∑ z : State Port,chi x z*walsh f z)=2^Fintype.card Port*f x := by
  refine Eq.trans ?_ (inverse f x)
  exact sum_congr (by ext z; simp) (fun _ _ => rfl)

theorem reflect (t : ℝ) (d neg : Bool) (x : State Port) :
    joined neg t (x ∘ perm d) = scale d neg x * joined neg t x := by
  apply mul_left_cancel₀ (show (2:ℝ)^Fintype.card Port≠0 from pow_ne_zero _ (by norm_num))
  rw [←generic_inverse,mul_left_comm _ (scale _ _ _),←generic_inverse,mul_sum]
  refine (Equiv.sum_comp (Equiv.ofBijective _ (image_bij d neg))
    (fun y => chi (x ∘ perm d) y * walsh (joined neg t) y)).symm.trans ?_
  exact sum_congr rfl (fun y _ => by
    change chi (x ∘ perm d) (imageSpin d neg y)*walsh (joined neg t) (imageSpin d neg y)=_
    rw [chi_move,dual,mul_assoc])

theorem physical (t : ℝ) (d : Bool) (x : State Port) :
    Gate165.cube t (x ∘ perm d) = Gate165.cube t x := by
  change joined false t _=joined false t _
  rw [reflect]
  simp [scale]

theorem zero (t : ℝ) (d : Bool) (x : State Port)
    (eq : x ∘ perm d = x) (ne : x (pin d) ≠ x (other d)) : joined true t x=0 := by
  have e := reflect t d true x
  have m : scale d true x = -1 := by
    simp only [scale,if_true,rel_eq,rel,if_neg ne]
  rw [eq,m,neg_one_mul] at e
  exact (mul_eq_zero.mp (show 2*joined true t x=0 by
    rw [two_mul,←neg_eq_iff_add_eq_zero]; exact e.symm)).resolve_left (by norm_num)

#print axioms dual
#print axioms reflect
#print axioms physical
#print axioms zero
end Transport166
