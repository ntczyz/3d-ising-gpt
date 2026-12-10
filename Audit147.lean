import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace Audit147
open scoped BigOperators

/-- Two choices of orientation of the same edge, before summing its translates. -/
noncomputable def port (energy direct exchanged : ℝ) : ℝ := (energy+direct-exchanged)/2

theorem reverse (c direct exchanged : ℝ) :
    port c direct exchanged + port c exchanged direct = c ∧
    port c direct exchanged - port c exchanged direct = direct-exchanged := by
  constructor <;> unfold port <;> ring

/-- After reanchoring the upper edge, the difference of the two orientations
is a sum of squares of central differences of the actual two-point function.
The permutation is one-step spatial translation on a finite transverse torus. -/
theorem central_difference {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) (g : ι → ℝ) :
    2 * (∑ x, (g x ^ 2 - g (p x) * g (p.symm x))) =
      ∑ x, (g (p x) - g (p.symm x))^2 := by
  have hp : (∑ x, g (p x)^2) = ∑ x, g x^2 := Equiv.sum_comp p (fun x => g x^2)
  have hm : (∑ x, g (p.symm x)^2) = ∑ x, g x^2 :=
    Equiv.sum_comp p.symm (fun x => g x^2)
  have split : (∑ x, (g (p x) - g (p.symm x))^2) =
      (∑ x, g (p x)^2)+(∑ x, g (p.symm x)^2)-
      2*(∑ x, g (p x)*g (p.symm x)) := by
    rw [Finset.mul_sum, ←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [split, hp, hm, Finset.sum_sub_distrib]
  ring

/-- One spatial axis of the checkerboard Fourier mode of the site-centred
physical energy. Pairing the endpoints of each actual bond kills it for
every spin configuration. Apply independently on both transverse axes. -/
theorem checkerboard_axis {ι : Type*} [Fintype ι] (p : Equiv.Perm ι)
    (χ spin : ι → ℝ) (flip : ∀ x, χ (p x) = -χ x) :
    (∑ x, χ x * (spin x * spin (p x) + spin x * spin (p.symm x))) = 0 := by
  have translate : (∑ x, χ x * (spin x * spin (p.symm x))) =
      ∑ x, -(χ x * (spin x * spin (p x))) := by
    calc
      _ = ∑ x, χ (p x) * (spin (p x) * spin (p.symm (p x))) :=
        (Equiv.sum_comp p (fun x => χ x * (spin x * spin (p.symm x)))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [flip, p.symm_apply_apply]
        ring
  simp only [mul_add, Finset.sum_add_distrib, translate, Finset.sum_neg_distrib]
  ring

/-- In the relative coordinate the free Green entries to ±e coincide
at every total momentum; both odd orientations kill the rank-one correction. -/
theorem odd_pair {k : Type*} [Field k] (diag opp g0 ge : k) :
    (diag-ge*ge/g0)-(opp-ge*ge/g0)=diag-opp := by ring

/-- Weighted incident Green row for any translation-invariant symmetric walk.
Here C stands for the contraction in the free complementary block,
B for the coupling of the origin to its four neighbours. -/
theorem weighted_origin {k : Type*} [Field k] (l g b c : k) (hg : g ≠ 0)
    (origin : l*g-b=1) (off : c=l*b) : c-b^2/g=l-1/g := by
  have hb : b=l*g-1 := by linear_combination -origin
  rw [off,hb]
  field_simp
  ring

/-- On a boundary momentum where only one hopping direction survives, the
energy resolvent satisfies a quadratic polynomial (h is one oriented hop). -/
theorem momentum_boundary {k : Type*} [Field k] [CharZero k]
    (l h g r : k) (hg : g≠0) (eqn : (l^2-4*h^2)*g^2=1)
    (hr : 8*r=l-1/g) : (l-8*r)^2=l^2-4*h^2 := by
  rw [hr]
  have a : l-(l-1/g)=1/g := by ring
  rw [a]
  field_simp
  linear_combination -eqn

/-- A full free-boundary elementary square. Multiplying all four spin sums by
the common partition denominator makes each correlation numerator polynomial. -/
theorem square (t : ℚ) :
    let z:=1+t^4
    let near:=t+t^3
    let across:=2*t^2
    let allFour:=2*t^2
    (allFour*z-near^2+near^2-across^2=2*t^2*(1-t^2)^2) ∧
    (allFour*z-near^2+across^2-near^2=0) := by
  dsimp
  constructor <;> ring

/-- Enumerate even high-temperature subgraphs on the square in cyclic order,
including the physical source signs, independently of the symbolic identity. -/
private def sourceProfile (target : List Bool) : List Nat := Id.run do
  let mut counts:=Array.mkArray 5 0
  for i in [:16] do
    let b := fun (j : Nat) => (i/2^(j%4))%2 == 1
    let source := (List.range 4).map (fun j => xor (b j) (b (j+3)))
    if source==target then
      let deg:=((List.range 4).filter b).length
      counts:=counts.set! deg (counts[deg]!+1)
  return counts.toList

theorem square_sources :
    sourceProfile [false,false,false,false]=[1,0,0,0,1] ∧
    sourceProfile [true,true,false,false]=[0,1,0,1,0] ∧
    sourceProfile [true,false,true,false]=[0,0,2,0,0] ∧
    sourceProfile [true,true,true,true]=[0,0,2,0,0] := by decide

/-- Independent finite excursion test. Origin-deleted square walks are counted
in both orientations. The margin exceeds every length checked. -/
private def oddMoments : Array Int := Id.run do
  let w:=43
  let zero:=21*w+21
  let e:=zero+1
  let minusE:=zero-1
  let mut row:=(Array.mkArray (w*w) (0:Int)).set! e 1
  let mut out : Array Int := #[1]
  for _ in [:18] do
    let mut next:=Array.mkArray (w*w) (0:Int)
    for i in [1:w-1] do
      for j in [1:w-1] do
        let v:=i*w+j
        if v != zero then
          next:=next.set! v (2*(row[v-1]!+row[v+1]!+row[v-w]!+row[v+w]!))
    row:=next
    out:=out.push (row[e]!-row[minusE]!)
  return out

theorem odd_moments :
    (List.range 19).all (fun n =>
      (16*(n+1):Int)*oddMoments[n]! ==
      (if n%2==0 then ((2:Nat)^(n+2)*(Nat.choose (n+2) ((n+2)/2))^2 : Int) else 0)) =
      true := by native_decide

#print axioms reverse
#print axioms central_difference
#print axioms checkerboard_axis
#print axioms odd_pair
#print axioms weighted_origin
#print axioms momentum_boundary
#print axioms square
#print axioms square_sources
#print axioms odd_moments
end Audit147
