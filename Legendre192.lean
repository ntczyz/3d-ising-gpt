import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Split a finite spin sum at one shared vertex, then remove its
Legendre term. A,B and C,D are the two partial partition functions
on the two sides with the vertex fixed at 0 or 1, omitting its site weight. -/
namespace Legendre192
noncomputable section
open Finset Real
open scoped BigOperators

def mix (A B x : ℝ) := A+x*B
def dual (p Z x : ℝ) := Real.log Z - p * Real.log x
def left (x C D : ℝ) := x*D/C
def one (x A B C D : ℝ) := x*B*D/(A*C)

theorem spin_sum {L R : Type*} [Fintype L] [Fintype R]
    (x : ℝ) (f : Bool → L → ℝ) (g : Bool → R → ℝ) :
    ((∑ i, ∑ j, f false i * g false j)+x*(∑ i, ∑ j, f true i * g true j)) =
    mix ((∑ i, f false i)*(∑ j, g false j)) ((∑ i, f true i)*(∑ j, g true j)) x := by
  unfold mix
  rw [sum_mul,sum_mul]
  simp only [mul_sum]

theorem restrict (A B C D x : ℝ) (hc : C≠0) :
    C * mix A B (left x C D) = mix (A*C) (B*D) x := by
  unfold mix left
  field_simp
  ring

/-- A and B may be restricted to any event on the first side. -/
theorem marginal (A B C D x a b : ℝ) (hc : C≠0) :
    mix (a*C) (b*D) x / mix (A*C) (B*D) x =
       mix a b (left x C D)/mix A B (left x C D) := by
  rw [←restrict a b C D x hc,←restrict A B C D x hc]
  exact mul_div_mul_left _ _ hc

theorem occupation (A B C D x : ℝ) (ha : A≠0) (hc : C≠0) :
    one x A B C D / (1+one x A B C D) = x*(B*D)/mix (A*C) (B*D) x := by
  rw [show 1+one x A B C D = mix (A*C) (B*D) x / (A*C) by
    unfold one mix
    field_simp
    ring]
  unfold one
  rw [mul_assoc x B D,div_eq_mul_inv (x*(B*D)) (A*C),
    div_eq_mul_inv (mix (A*C) (B*D) x) (A*C),mul_div_mul_right _ _ (inv_ne_zero (mul_ne_zero ha hc))]

theorem fields (A B C D x : ℝ) (ha : A≠0) (hc : C≠0) :
    left x C D * left x A B = x*one x A B C D := by
  unfold left one
  field_simp
  ring

theorem partitions (A B C D x : ℝ) (ha : A≠0) (hc : C≠0) :
    mix A B (left x C D)*mix C D (left x A B)=
       mix (A*C) (B*D) x*(1+one x A B C D) := by
  unfold mix left one
  field_simp
  ring

theorem glue (A B C D x p : ℝ) (ha : 0<A) (hb : 0<B) (hc : 0<C)
    (hd : 0<D) (hx : 0<x) :
    dual p (mix (A*C) (B*D) x) x =
     dual p (mix A B (left x C D)) (left x C D) +
     dual p (mix C D (left x A B)) (left x A B) -
     dual p (1+one x A B C D) (one x A B C D) := by
  have h1 : 0<left x C D := by unfold left; positivity
  have h2 : 0<left x A B := by unfold left; positivity
  have h3 : 0<one x A B C D := by unfold one; positivity
  have h4 : 0<mix A B (left x C D) := by unfold mix; positivity
  have h5 : 0<mix C D (left x A B) := by unfold mix; positivity
  have h6 : 0<mix (A*C) (B*D) x := by unfold mix; positivity
  have h7 : 0<1+one x A B C D := by positivity
  have f := congrArg Real.log (fields A B C D x ha.ne' hc.ne')
  have g := congrArg Real.log (partitions A B C D x ha.ne' hc.ne')
  rw [Real.log_mul h1.ne' h2.ne',Real.log_mul hx.ne' h3.ne'] at f
  rw [Real.log_mul h4.ne' h5.ne',Real.log_mul h6.ne' h7.ne'] at g
  unfold dual
  linear_combination p*f - g

theorem mixed_zero (L R : ℝ → ℝ) (H x y x' y' : ℝ)
    (G : ℝ → ℝ → ℝ) (add : ∀ u v,G u v=L u+R v-H) :
    G x y-G x' y-G x y'+G x' y'=0 := by
  simp only [add]; ring

#print axioms spin_sum
#print axioms restrict
#print axioms marginal
#print axioms occupation
#print axioms fields
#print axioms partitions
#print axioms glue
#print axioms mixed_zero
end
end Legendre192
