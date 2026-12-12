import Bridge159
open Finset
open scoped BigOperators
noncomputable section
namespace Bridge159

inductive Kind where
  | outer | enter | middle | exit | absent
  deriving DecidableEq
open Kind

def weight : Kind → ℝ
  | outer => 100
  | enter => 140
  | middle => 130
  | exit => 91
  | absent => 0

def child : Kind → Fin 5 → Kind
  | outer,i => if i.val<3 then outer else if i.val=3 then enter else absent
  | enter,i => if i.val<4 then middle else exit
  | middle,i => if i.val<3 then middle else exit
  | exit,i => if i.val<4 then outer else absent
  | absent,_ => absent

theorem capacity (a : Kind) :
    (∑ i,weight (child a i)) ≤ 22/5 * weight a := by
  cases a <;> norm_num [child,weight,Fin.sum_univ_succ]

/-- First-hit path families. The previous directed edge has type a.
The natural number is a lower bound on the remaining distance. -/
inductive Stops (t : ℝ) : Kind → ℕ → ℝ → Prop
  | dropped (a : Kind) (m : ℕ) : Stops t a m 0
  | terminal (a : Kind) (h : a≠absent) : Stops t a 0 1
  | step {a : Kind} {n m : ℕ} (len : m≤n+1) (z : Fin 5 → ℝ)
      (p : ∀ i,Stops t (child a i) n (z i)) : Stops t a m (t * ∑ i,z i)

theorem Stops.bound {t : ℝ} (ht : 0≤t) (lt : t≤5/22)
    {a : Kind} {m : ℕ} {z : ℝ} (w : Stops t a m z) :
    91*z ≤ weight a * (22/5*t)^m := by
  have lo : 0 ≤ 22/5*t := by positivity
  have hi : 22/5*t ≤ 1 := by linarith
  induction w with
  | dropped a m => cases a <;> simp only [weight,mul_zero] <;> positivity
  | terminal a h => cases a <;> norm_num [weight] at *
  | @step a n m len z p ih =>
    have h : 0 ≤ weight a := by cases a <;> norm_num [weight]
    calc
      _ = t * (∑ i, 91*z i) := by rw [←mul_sum]; ring
      _ ≤ t * (∑ i, weight (child a i) * (22/5*t)^n) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ih i) ht
      _ ≤ t * ((22/5 * weight a) * (22/5*t)^n) := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (capacity a) (pow_nonneg lo _)) ht
      _ = weight a * (22/5*t)^(n+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one lo hi len) h

theorem starts {t : ℝ} (ht : 0≤t) (lt : t≤5/22)
    {m : ℕ} {z : ℝ} (w : Stops t outer m z) :
    z ≤ 100/91 * (22/5*t)^m := by
  have e := w.bound ht lt
  change 91*z ≤ 100 * (22/5*t)^m at e
  linarith

#print axioms capacity
#print axioms Stops.bound
#print axioms starts
end Bridge159
