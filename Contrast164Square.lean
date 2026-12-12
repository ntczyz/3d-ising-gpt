import Contrast164Rank
open Tile148 Finset Real Matrix
open scoped BigOperators
noncomputable section
namespace Contrast164
variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

abbrev Quad := Bool × Bool × Bool × Bool

def path (u v : ℝ) (a b t : Bool) := link u a t * link v t b / 2

def loopWeight (u v : ℝ) (z : Quad) :=
  path u v z.1 z.2.1 z.2.2.1 * path u v z.1 z.2.1 z.2.2.2 / 4

theorem pathSum (u v : ℝ) (a b : Bool) :
    (∑ t, path u v a b t) = link (u*v) a b := by
  simp only [Fintype.sum_bool,path,link,show spin false=1 from rfl,show spin true=(-1) from rfl]
  ring

theorem squareSum (u v : ℝ) :
    (∑ z, loopWeight u v z) = 1+(u*v)^2 := by
  simp only [Quad,Fintype.sum_prod_type,loopWeight,←Finset.sum_div,←Finset.mul_sum,
      ←Finset.sum_mul,pathSum]
  simp [Fintype.sum_bool,link,spin]
  ring

def face (K : ℝ) (x y : Bool) :=
  loopWeight (same (tanh (2*K)) x false) (same (tanh (2*K)) y false)

theorem faceSum (K : ℝ) (x y : Bool) :
    (∑ z, face K x y z) = tile (tanh (2*K)^4) x y := by
  rw [face,squareSum]
  cases x <;> cases y <;> simp [tile,same]
  ring

theorem leaves (u : O → ℝ) (s : Config O) :
    (∑ t : Config O, ∏ o, link (u o) (s o) (t o)/2) = 1 := by
  have e := Finset.prod_univ_sum (fun _ : O => (Finset.univ : Finset Bool))
    (fun o y => link (u o) (s o) y / 2)
  rw [Fintype.piFinset_univ] at e
  rw [←e]
  apply prod_eq_one
  intro o _
  simp only [Fintype.sum_bool,link,show spin false=1 from rfl,show spin true=(-1) from rfl]
  ring

def packed (K : ℝ) (x y : Config I) (u : O → ℝ) (s : (I → Quad) → Config O) :=
  ∑ z : I → Quad, ∑ t : Config O,
    (∏ i, face K (x i) (y i) (z i)) * ∏ o, link (u o) (s z o) (t o)/2

theorem packed_eq (K : ℝ) (x y : Config I) (u : O → ℝ) (s : (I → Quad) → Config O) :
    packed K x y u s = power I (tile (tanh (2*K)^4)) x y := by
  simp only [packed,←Finset.mul_sum,leaves,mul_one,power,Matrix.of_apply]
  have e := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset Quad))
    (fun i z => face K (x i) (y i) z)
  rw [Fintype.piFinset_univ] at e
  rw [←e]
  simp only [faceSum]

theorem square_nz {K : ℝ} (h : K ≠ 0) : tanh (2*K)^4 ≠ 0 := by
  intro e
  apply nonzero h 0
  rw [rise,show 4*0+8=4*2 by decide,pow_mul,e]
  norm_num

#print axioms squareSum
#print axioms faceSum
#print axioms leaves
#print axioms packed_eq
#print axioms square_nz
end Contrast164
