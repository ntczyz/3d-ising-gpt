import Bridge158Count
import Bridge158Orthogonal
open Finset Flip158 Mirror150 Tile148
open scoped BigOperators Matrix
noncomputable section
namespace Bridge158
variable {n : ℕ} {b : ℝ}

def multiplicity (b : ℝ) (n k : ℕ) :=
  if (-1:ℝ)^k=b*(-1:ℝ)^n then (2*n+1).choose k else 0

theorem eigen_product {R : Type*} [CommMonoid R] (hb : b^2=1) (n : ℕ) (f : ℝ → R) :
    (∏ w : L n,f (eigen b w)) = ∏ k ∈ range (2*n+2), f (level n k) ^ multiplicity b n k := by
  have map : ∀ w∈(univ : Finset (L n)), (negatives b w).card ∈ range (2*n+2) := by
    intro w _
    have le := card_le_univ (negatives b w)
    rw [pos_card] at le
    exact mem_range.mpr (by omega)
  rw [←prod_fiberwise_of_maps_to (g:=fun w => (negatives b w).card) map]
  apply prod_congr rfl
  intro k _
  have idx : (univ.filter fun w : L n => (negatives b w).card=k) = labels b n k := by
    ext w
    simp [labels,eigen_level hb]
  rw [idx,show multiplicity b n k=(labels b n k).card from (count hb n k).symm,←prod_const]
  apply prod_congr rfl
  intro w hw
  rw [(mem_filter.mp hw).2]

theorem shift (b x : ℝ) (n : ℕ) :
    ((x • (1 : Sq (L n)) - Q b n)).det = ∏ w : L n,(x-eigen b w) := by
  let T := ((2:ℝ)^n)⁻¹ • (basis n)ᵀ
  have undo : T * basis n=1 := inverse n
  have eq : T * (x • (1 : Sq (L n)) - Q b n) * basis n =
      Matrix.diagonal (fun w => x-eigen b w) := by
    have d : T * Q b n * basis n = Matrix.diagonal (eigen b) := diagonalized b n
    rw [mul_sub,sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,undo,d,
      ←Matrix.diagonal_one,←Matrix.diagonal_smul,Matrix.diagonal_sub]
    simp
  have e := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_right_comm,←Matrix.det_mul,
    undo,Matrix.det_one,one_mul] at e
  exact e

theorem characteristic (hb : b^2=1) (x : ℝ) (n : ℕ) :
    (x • (1 : Sq (L n)) - Q b n).det =
      ∏ k ∈ range (2*n+2), (x-level n k)^multiplicity b n k := by
  rw [shift]
  exact eigen_product hb n (fun y => x-y)

theorem positive_count (n : ℕ) :
    (univ.filter fun w : L n => eigen 1 w=1).card = (2*n+1).choose n := by
  have h : level n n=1 := by unfold level; ring
  simpa only [labels,h,one_mul] using
    count_valid (b:=1) (by norm_num) n n (by simp)

theorem negative_count (n : ℕ) :
    (univ.filter fun w : L n => eigen (-1) w= -1).card = (2*n+1).choose n := by
  have h : level n (n+1)= -1 := by unfold level; push_cast; ring
  have e : (2*n+1).choose (n+1) = (2*n+1).choose n := by
    rw [show n+1=2*n+1-n by omega,Nat.choose_symm (by omega)]
  simpa only [labels,h,e] using
    count_valid (b:= -1) (by norm_num) n (n+1) (by rw [pow_succ'])

#print axioms characteristic
#print axioms positive_count
#print axioms negative_count
end Bridge158
