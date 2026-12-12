import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset
open scoped BigOperators
noncomputable section
namespace Transport165
variable {I : Type*} [Fintype I] {x : ℝ}

def delta (x : ℝ) := (1-x)/(1+x)
def eta (x : ℝ) := (1+x*delta x^2)/(1+x)

theorem d_range (h : 0<x) (g : x<1) : 0 < delta x ∧ delta x < 1 := by
  have p : 0<1+x := by linarith
  exact ⟨div_pos (by linarith) p,(div_lt_iff p).mpr (by linarith)⟩

theorem e_range (h : 0<x) (g : x<1) : delta x < eta x ∧ eta x < 1 := by
  have ⟨a,b⟩ := d_range h g
  have q : 0<1+x := by linarith
  constructor
  · rw [eta,lt_div_iff q]
    have u : x*delta x < 1 := lt_trans (mul_lt_mul_of_pos_left b h) (by simpa using g)
    linarith only [mul_pos (sub_pos.mpr b) (sub_pos.mpr u)]
  · rw [eta,div_lt_iff q]
    have u := mul_lt_mul_of_pos_left (show delta x^2<1 by nlinarith) h
    linarith

theorem e_value (h : 0<x) : eta x = 1-4*x^2/(1+x)^3 := by
  rw [eta,delta]
  field_simp [show 1+x≠0 by linarith]
  ring

theorem ratio (h : 0<x) {p q : ℝ} (a : x*p≤q) (b : x*q≤p) :
    |p-q| ≤ delta x*(p+q) := by
  rw [delta,div_mul_eq_mul_div,le_div_iff (show 0<1+x by linarith)]
  rcases le_total p q with t|t
  · rw [abs_of_nonpos (sub_nonpos.mpr t)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr t)]
    linarith

theorem pair_sum (T : I ≃ I) (f w : I → ℝ) (r : ℝ)
    (h : ∀ i, f i+f (T i) ≤ r*(w i+w (T i))) :
    (∑ i, f i) ≤ r*∑ i, w i := by
  have s := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,Equiv.sum_comp T f,←mul_sum,sum_add_distrib,Equiv.sum_comp T w] at s
  linarith

theorem signed_bound (T : I ≃ I) (f w : I → ℝ) (r : ℝ)
    (h : ∀ i, |f i+f (T i)| ≤ r*(w i+w (T i))) :
    |∑ i, f i| ≤ r*∑ i, w i := by
  rw [abs_le]
  refine ⟨?_,pair_sum T f w r (fun i => (abs_le.mp (h i)).2)⟩
  have u := pair_sum T (fun i => -f i) w r (fun i => by
    have e := (abs_le.mp (h i)).1
    change -f i + -(f (T i)) ≤ r*(w i+w (T i))
    linarith)
  rw [sum_neg_distrib] at u
  linarith

theorem twisted (h : 0<x) (T : I ≃ I) (w : I → ℝ) (s : I → Bool)
    (neg : ∀ i, s (T i) = !(s i))
    (a : ∀ i, x*w i ≤ w (T i)) (b : ∀ i, x*w (T i) ≤ w i) :
    |∑ i, (if s i then -w i else w i)| ≤ delta x*∑ i, w i := by
  refine signed_bound T _ _ _ (fun i => ?_)
  rw [neg]
  cases s i <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
    if_true,if_false]
  · simpa only [sub_eq_add_neg] using ratio h (a i) (b i)
  · rw [add_comm,←sub_eq_add_neg,abs_sub_comm]
    exact ratio h (a i) (b i)

def loss (x : ℝ) (m : Bool × Bool) :=
  (if m.1 then delta x else 1)*(if m.2 then delta x else 1)

def both (m : Bool × Bool) := (!m.1,!m.2)

theorem loss_pos (h : 0<x) (g : x<1) (m : Bool × Bool) : 0<loss x m := by
  have d := (d_range h g).1
  unfold loss
  split <;> split <;> simp [mul_pos d d,d]

theorem pair_loss (h : 0<x) (g : x<1) (m : Bool × Bool) {p q : ℝ}
    (p0 : 0≤p) (q0 : 0≤q) (a : x*p≤q) (b : x*q≤p) :
    p*loss x m + q*loss x (both m) ≤ eta x*(p+q) := by
  have ⟨u,v⟩ := d_range h g
  have d : 0≤1-delta x^2 := by nlinarith
  have same : p*delta x+q*delta x ≤ eta x*(p+q) := by
    rw [←add_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (e_range h g).1.le (add_nonneg p0 q0)
  rcases m with ⟨_|_,_|_⟩ <;> simp [loss,both]
  · rw [eta,div_mul_eq_mul_div,le_div_iff (show 0<1+x by linarith)]
    linarith only [mul_nonneg d (sub_nonneg.mpr a)]
  · exact same
  · exact same
  · rw [eta,div_mul_eq_mul_div,le_div_iff (show 0<1+x by linarith)]
    linarith only [mul_nonneg d (sub_nonneg.mpr b)]

#print axioms d_range
#print axioms e_range
#print axioms e_value
#print axioms twisted
#print axioms pair_loss
end Transport165
