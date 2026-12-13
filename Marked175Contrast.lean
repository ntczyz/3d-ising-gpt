import Marked175Law
import Mathlib.Tactic.LinearCombination
open Gate165 Grid165 Coarse169 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Marked175
variable {m n p : ℕ} (K : Couplings (Large m n p))

def conn (r : Segment p) (d : Bool) :=
  raw K (fun q => edge 0 false q * edge r d q) - raw K (edge 0 false) * raw K (edge r d)

def centered (r : Segment p) (s : Labels m n p) :=
  edge 0 false (label s) * mean (splitK K s false) (fun u => bond 0 u * bond r u) -
    raw K (edge 0 false) * mean (splitK K s false) (bond r)

theorem mean_mul (J : Couplings (Cells m n p)) (a : ℝ) (F : State (Cells m n p) → ℝ) :
    mean J (fun u => a * F u) = a*mean J F := by
  rw [mean,mean,←mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)

theorem one (r : Segment p) (d : Bool) :
    raw K (edge r d)=mix K (fun s => edge r d (label s)*mean (splitK K s false) (bond r)) := by
  rw [condition K (edge r d) (fun q u => edge r d q * bond r u) (marked r d)]
  simp only [mean_mul]

theorem two (r : Segment p) (d : Bool) :
    raw K (fun q => edge 0 false q * edge r d q) =
      mix K (fun s => edge 0 false (label s)*edge r d (label s)*
        mean (splitK K s false) (fun u => bond 0 u * bond r u)) := by
  have h (q : State (Box m n p)) (t : Gauge (Cells m n p)) :
      edge 0 false (act A (B (torus m n p)) q t) * edge r d (act A (B (torus m n p)) q t) =
      (edge 0 false q * edge r d q) * (bond 0 t.2 * bond r t.2) := by
    rw [marked,marked,mul_mul_mul_comm]
  rw [condition K _ (fun q u => (edge 0 false q * edge r d q)*(bond 0 u * bond r u)) h]
  simp only [mean_mul]

theorem via_center (r : Segment p) (d : Bool) :
    conn K r d = mix K (fun s => edge r d (label s) * centered K r s) := by
  rw [conn,two,one K r d,mix,mix,mix,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl (fun s _ => by unfold centered;ring)

theorem parity_sq (r : Segment p) (q : State (Box m n p)) :
    parity r q ^ 2=1 := by rw [parity,mul_pow,edge_sq,edge_sq,mul_one]

theorem pick {a b : ℝ} (ha : a^2=1) (hb : b^2=1) :
    1+a*b = if b=a then 2 else 0 := by
  split
  · subst b
    nlinarith
  · rename_i ne
    have t : (b-a)*(b+a)=0 := by nlinarith
    have v := (mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ne)
    rw [show b = -a by linarith]
    nlinarith

/-- The entire difference/sum, including the covariance of the conditional means,
comes from just one parity sector. No spatial translation averaging is used. -/
theorem contrast (r : Segment p) (a : ℝ) (ha : a^2=1) :
    conn K r true + a*conn K r false =
      2 * ∑ s ∈ (reps m n p).filter (fun s => parity r (label s)=a),
        prob K s * (edge r true (label s) * centered K r s) := by
  rw [via_center,via_center,mix,mix,mul_sum,←sum_add_distrib,sum_filter,mul_sum]
  apply sum_congr rfl
  intro s _
  have t := gate r (label s) a
  rw [pick ha (parity_sq r (label s))] at t
  split at t <;> rename_i e
  · rw [if_pos e]
    linear_combination prob K s * centered K r s * t
  · rw [if_neg e]
    linear_combination prob K s * centered K r s * t

#print axioms one
#print axioms two
#print axioms via_center
#print axioms contrast
end Marked175
