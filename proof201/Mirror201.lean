import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Mirror201
open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- Conditional spin means, signed fields allowed. The two mirror correlations
are precisely the averages of the squares of the two means. -/
theorem reflect_gap {I : Type*} [Fintype I] (p m n F : I → ℝ) (c B : ℝ)
    (w : ∀ i,0≤p i) (mass : ∑ i,p i=1)
    (dss : ∀ i,F i-m i*n i≤c)
    (a : ∑ i,p i*(m i)^2≤B) (b : ∑ i,p i*(n i)^2≤B) :
    (∑ i,p i*F i)-c≤B := by
  have h : (∑ i,p i*F i) ≤ ∑ i,(p i*c+(p i*(m i)^2+p i*(n i)^2)/2) := by
    apply sum_le_sum
    intro i _
    have z : F i ≤ c+((m i)^2+(n i)^2)/2 := by nlinarith [dss i,sq_nonneg (m i-n i)]
    linarith only [mul_le_mul_of_nonneg_left z (w i)]
  rw [sum_add_distrib,←sum_mul,mass,one_mul,←sum_div,sum_add_distrib] at h
  linarith only [a,b,h]

theorem axis (R d : ℝ) (p : 0<R) (h : R≤d) : 18/(1+2*d) ≤ 9/R := by
  rw [div_le_div_iff (by linarith) p]
  linarith

/-- The second reflection is on the other side of the previous open box.
The final open interval contains (-4R,4R). -/
def AxisReady (f : ℤ → ℤ → ℝ) (R : ℤ) : Prop :=
  (∀ a b c d : ℤ, a≤c → d≤b → f c d≤f a b) ∧
  (∀ a b : ℤ, a≤ -2*R → 2*R≤b →
    f a (2*b-a)-f a b ≤ 9/(R:ℝ) ∧ f (2*a-b) b-f a b ≤ 9/(R:ℝ))

theorem two_walls (f : ℤ → ℤ → ℝ) (R : ℤ) (h : 0<R) (ready : AxisReady f R) :
    f (-4*R) (4*R)-f (-2*R) (2*R) ≤ 18/(R:ℝ) := by
  obtain ⟨sub,flip⟩ := ready
  have i := (flip (-2*R) (2*R) le_rfl le_rfl).1
  rw [show 2*(2*R)- -2*R=6*R by ring] at i
  have j := (flip (-2*R) (6*R) le_rfl (by omega)).2
  rw [show 2*(-2*R)-6*R= -10*R by ring] at j
  have k := sub (-10*R) (6*R) (-4*R) (4*R) (by omega) (by omega)
  simp only [div_eq_mul_inv] at i j ⊢
  linarith only [i,j,k]

def span (R : ℤ) := (-2*R,2*R)
abbrev EdgeBox := ℤ × ℤ
theorem enlarge (f : EdgeBox → EdgeBox → EdgeBox → ℝ) (R : ℤ) (h : 0<R)
    (x : AxisReady (fun a b => f (a,b) (span R) (span R)) R)
    (y : AxisReady (fun a b => f (span (2*R)) (a,b) (span R)) R)
    (z : AxisReady (fun a b => f (span (2*R)) (span (2*R)) (a,b)) R) :
    f (span (2*R)) (span (2*R)) (span (2*R))-f (span R) (span R) (span R) ≤54/(R:ℝ) := by
  have a := two_walls _ R h x
  have b := two_walls _ R h y
  have c := two_walls _ R h z
  simp only [span,show -2*(2*R)= -4*R by ring,show 2*(2*R)=4*R by ring] at a b c ⊢
  simp only [div_eq_mul_inv] at a b c ⊢
  linarith only [a,b,c]

theorem boxes (u : ℕ → ℝ) (x : ℝ) (R : ℕ) (hr : 1≤R)
    (g : ∀ L : ℕ,R≤L → u (2*L)-u L ≤ 54/(L:ℝ))
    (lim : Tendsto (fun j : ℕ => u (2^j*R)) atTop (𝓝 x)) : x-u R ≤ 108/(R:ℝ) := by
  have b (j : ℕ) : u (2^j*R)-u R+108/((2:ℝ)^j*R) ≤ 108/(R:ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have q : R≤2^j*R := le_mul_of_one_le_left (by omega) (Nat.one_le_two_pow)
      have h := g _ q
      push_cast at h
      rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
      have r : 108/(2*((2:ℝ)^j*R)) = 54/((2:ℝ)^j*R) := by
        rw [←div_div]; ring
      rw [r]
      simp only [div_eq_mul_inv] at ih h ⊢
      linarith only [ih,h]
  have l : x ≤ u R+108/(R:ℝ) := by
    apply le_of_tendsto' lim
    intro j
    have e : 0≤108/((2:ℝ)^j*R) := by positivity
    linarith only [b j,e]
  linarith only [l]

#print axioms reflect_gap
#print axioms axis
#print axioms two_walls
#print axioms enlarge
#print axioms boxes
end
end Mirror201
