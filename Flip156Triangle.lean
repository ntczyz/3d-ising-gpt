import Flip156Grid
open Finset Tile148 Pauli149 Bridge155 Corner155
open scoped Matrix BigOperators
noncomputable section
namespace Flip156

def low (t : ℝ) := 1-t^3
def high (t : ℝ) := 1+t^3
def plus {I : Type*} : Config I := fun _ => false

theorem low_nonneg {t : ℝ} (ht : 0≤t) (lt : t≤1) : 0≤low t := by
  unfold low
  have p : 0≤ (1-t)*(1+t+t^2) := mul_nonneg (by linarith) (by positivity)
  linarith

theorem high_pos {t : ℝ} (ht : 0≤t) : 0<high t := by
  unfold high
  exact add_pos_of_pos_of_nonneg one_pos (pow_nonneg ht _)

theorem local_ratio {t : ℝ} (ht : 0≤t) (lt : t≤1) :
    0 ≤ high t*(t-t^2) ∧ high t*(t-t^2) ≤ low t*(t+t^2) := by
  constructor
  · exact mul_nonneg (high_pos ht).le (by nlinarith)
  have h : 0 ≤ 2*t^2*(1-t^2) := mul_nonneg (by positivity) (by nlinarith)
  unfold high low
  linarith

theorem triangle_plus (t : ℝ) (x y : Bool) :
    4*((1+t*(spin x*spin y))*edge t false x*edge t false y)=
    high t + (t+t^2)*spin x + (t+t^2)*spin y + (t+t^2)*(spin x*spin y) := by
  cases x <;> cases y <;> simp [high,spin,edge] <;> ring

theorem triangle_cut (t : ℝ) (i j : Bool) (h : i≠j) (x y : Bool) :
    4*((1+t*(spin x*spin y))*edge t i x*edge t j y)=
    low t + (t-t^2)*spin i*spin x + (t-t^2)*spin j*spin y + (t-t^2)*(spin x*spin y) := by
  cases i <;> cases j <;> cases x <;> cases y <;> simp [low,spin,edge] at * <;> ring

namespace Dom
variable {X : Type*} [Grid X]

theorem triangle (t : ℝ) (ht : 0≤t) (lt : t≤1) (i j : Bool) (h : i≠j)
    {a b : X → Bool} (ha : Lin a) (hb : Lin b) :
    Dom (fun x => low t*((1+t*(spin (a x)*spin (b x)))*edge t false (a x)*edge t false (b x)))
        (fun x => high t*((1+t*(spin (a x)*spin (b x)))*edge t i (a x)*edge t j (b x))) := by
  have p := local_ratio ht lt
  have s (k : Bool) : |high t*(t-t^2)*spin k| ≤ low t*(t+t^2) := by
    rw [abs_mul,abs_of_nonneg p.1]
    cases k <;> simpa [spin] using p.2
  have v : |high t*(t-t^2)| ≤ low t*(t+t^2) := by rw [abs_of_nonneg p.1];exact p.2
  have c : |high t*low t| ≤ low t*high t := by
    rw [abs_of_nonneg (mul_nonneg (high_pos ht).le (low_nonneg ht lt)),mul_comm]
  have q := mul (const (X:=X) (show |(1:ℝ)/4|≤1/4 by rw [abs_of_nonneg (by norm_num)]))
    (add (add (add (const c) (atom ha.toSpin (s i))) (atom hb.toSpin (s j)))
      (atom (ha.toSpin.prod hb.toSpin) v))
  convert q using 1
  · funext x
    have p := triangle_plus t (a x) (b x)
    linear_combination low t / 4 * p
  · funext x
    have p := triangle_cut t i j h (a x) (b x)
    linear_combination high t / 4 * p

theorem external (t : ℝ) (ht : 0≤t) (i : Bool) {a : X → Bool} (ha : Lin a) :
    Dom (fun x => edge t false (a x)) (fun x => edge t i (a x)) := by
  have p : |t*spin i| ≤ t := by
    rw [abs_mul,abs_of_nonneg ht]
    cases i <;> simp [spin]
  have d := mul (const (X:=X) (show |(1:ℝ)/2|≤1/2 by rw [abs_of_nonneg (by norm_num)]))
    (add one (atom ha.toSpin p))
  convert d using 1 <;> funext <;> simp [edge,spin] <;> ring

end Dom
#print axioms Dom.triangle
#print axioms Dom.external
end Flip156
