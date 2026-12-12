import Fold151RankMGF
import Words151

open Finset Mirror150 Tile148 Return150 Pauli149 Words151
open scoped BigOperators Matrix
noncomputable section
namespace Fold151Rank
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => Config I

structure Kernel (M : Mat I) (l : List I) (h : Config I → ℝ) (α c : ℝ) : Prop where
  pos : Positive M
  h0 : ∀ i, 0 ≤ h i
  hp : 0 < h plus
  eig : M *ᵥ h = α • h
  ap : 0 < α
  nd : l.Nodup
  stab : ∀ i∈l, Stable M (changeAt i) c

variable {M : Mat I} {l : List I} {h : Config I → ℝ} {α c a : ℝ}

theorem general_row (k : Kernel M l h α c)
    (ha : 1≤a) (step : 2*(a-1)*c^2≤1) (x : X) :
    (boost l M a *ᵥ h) x ≤ (2*a*α)*h x := by
  let w : X → ℝ := fun y => M x y*h y
  have pos (y : X) : 0 ≤ w y := mul_nonneg (k.pos _ _) (k.h0 _)
  have cmp (i : I) (hi : i∈l) (y : X) : w y ≤ c^2*w (changeAt i y) := by
    have u := k.stab i hi
    have b := u.eigen k.h0 k.ap k.eig y
    have d := u.right x y
    dsimp only [w]
    refine le_trans (mul_le_mul d b (k.h0 y) ((u.pos _ _).trans d)) ?_
    exact le_of_eq (by ring)
  have z := moment w l k.nd pos a _ ha step cmp
  have hs : (∑ y, w y)=α*h x := congrFun k.eig x
  rw [hs,← mul_assoc] at z
  refine le_trans (le_of_eq ?_) z
  simp only [Matrix.mulVec,Matrix.dotProduct,boost,w]
  exact sum_congr rfl fun i _ => by ring

theorem positive_process (M : Mat I) (pos : Positive M) (R : ℕ) (l : List I) :
    Positive (process R M l) := by
  induction l generalizing M with
  | nil => exact pos
  | cons i _ ih => exact ih _ (positive_cut pos _ _)

theorem nonnegative_test (pos : Positive M) {z : ℝ} (hz : 0≤z)
    (R : ℕ) (l : List I) : 0 ≤ test R l M z :=
  positive_process _ (fun i j => mul_nonneg hz (pos i j)) R l plus plus

theorem general_test (k : Kernel M l h α c)
    (ha : 1≤a) (step : 2*(a-1)*c^2≤1) (R : ℕ) :
    0 ≤ test R l (boost l M a) (2*a*α)⁻¹ ∧
    test R l (boost l M a) (2*a*α)⁻¹ ≤ 1 := by
  have ap := k.ap
  let B := boost l M a
  have pos : Positive ((2*a*α)⁻¹ • B) := by
    intro i j
    change 0 ≤ (2*a*α)⁻¹ * (M i j * a^rank l j)
    have p := k.pos i j
    positivity
  have major : Major ((2*a*α)⁻¹ • B) h := by
    intro x
    simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
    rw [inv_mul_le_iff (by positivity),←mul_assoc 2 a α]
    exact general_row k ha step x
  let J := process R ((2*a*α)⁻¹ • B) l
  have p : Positive J := positive_process _ pos R l
  have u := pass_major R pos k.h0 major l plus
  refine ⟨p plus plus,?_⟩
  apply le_of_mul_le_mul_right _ k.hp
  rw [one_mul]
  apply le_trans _ u
  exact single_le_sum (s:=univ) (f:=fun i => J plus i * h i)
    (fun i _ => mul_nonneg (p _ _) (k.h0 _)) (mem_univ plus)

def score (l : List I) (w : List X) : ℕ := (w.map (rank l)).sum

theorem boost_product (l : List I) (M : Mat I) (a : ℝ) (x : X) (w : List X) :
    productPath (boost l M a) x w = a^score l w * productPath M x w := by
  induction w generalizing x with
  | nil => simp [score,productPath]
  | cons y w ih =>
    rw [productPath,productPath,ih,show score l (y::w)=rank l y+score l w by simp [score],pow_add]
    simp only [boost]
    ring

theorem path_pos (pos : Positive M) (x : X) (w : List X) : 0 ≤ productPath M x w := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons y w ih => exact mul_nonneg (pos x y) (ih y)

def law (M : Mat I) (z : ℝ) (w : List X) := z^w.length * productPath M plus w

theorem tilted_pack (k : Kernel M l h α c)
    (ha : 1≤a) (step : 2*(a-1)*c^2≤1) (R m : ℕ) {z : ℝ} (hz : 0<z) :
    (∑ w ∈ pack plus (words R l) m, law M z w *
      (a^score l w / (2*a*α*z)^w.length)) ≤ 1 := by
  obtain ⟨lo,hi⟩ := general_test k ha step R
  have u := pow_le_one m lo hi
  rw [power_sum] at u
  refine le_trans (le_of_eq (sum_congr rfl ?_)) u
  intro w _
  rw [boost_product,law,mul_pow (2*a*α) z,inv_pow,div_eq_mul_inv,mul_inv_rev]
  have nz := (pow_pos hz w.length).ne'
  have e := mul_inv_cancel nz
  calc
    _ = z^w.length*(z^w.length)⁻¹ * (((2*a*α)^w.length)⁻¹*(a^score l w * productPath M plus w)) := by ring
    _ = _ := by rw [e,one_mul]

#print axioms general_row
#print axioms general_test
#print axioms boost_product
#print axioms tilted_pack
end Fold151Rank
