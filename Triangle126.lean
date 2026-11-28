import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
namespace Triangle126
open Matrix
open scoped Matrix BigOperators
variable {R : Type*} [Field R]
variable {n : Type*} [Fintype n] [DecidableEq n]

-- Updating a single spin, with any number of spectator states. Reindexing
-- both sides into the actual bit order preserves this determinant.
theorem propagation (a : R) (S : Type*) [Fintype S] [DecidableEq S] :
    (blockDiagonal (fun _ : S => (!![a,a⁻¹;a⁻¹,a] : Matrix (Fin 2) (Fin 2) R))).det =
      (a^2-(a⁻¹)^2)^(Fintype.card S) := by
  rw [det_blockDiagonal]
  simp [det_fin_two_of,pow_two]

-- Diagonal interaction in paired spectator coordinates: flipping one spin
-- swaps the positive and negative Boltzmann exponents.
theorem diagonal_gate (a : R) (ha : a ≠ 0) (S : Type*) [Fintype S] [DecidableEq S] :
    (blockDiagonal (fun _ : S => (!![a,0;0,a⁻¹] : Matrix (Fin 2) (Fin 2) R))).det = 1 := by
  rw [det_blockDiagonal]
  simp [det_fin_two_of,ha]

theorem ordered_product (G : List (Matrix n n R)) :
    G.prod.det = (G.map Matrix.det).prod := by
  induction G with
  | nil => simp
  | cons a tl ih => simp [det_mul,ih]

theorem corner (U D V : Matrix n n R) (hd : D.det=1) :
    (U*D*Vᵀ).det = U.det*V.det := by simp [det_mul,hd]

-- h,v denote the single physical spin gate determinants. Each has
-- 2^(mL-1) spectator configurations per updated physical spin.
theorem doubled (F C : Matrix n n R) (h v : R) (k j : Nat)
    (hf : F.det = h^k*v^k) (hc : C.det=h^j) :
    (F*C*Fᵀ).det = h^(2*k+j)*v^(2*k) := by
  simp only [det_mul,det_transpose,hf,hc,pow_add,two_mul]
  ring

-- j is the full N-spin seam exponent. A half contains m(m-1)/2
-- superspin propagation bonds in each orientation.
theorem physical_counts (m j k : Nat) (hm : 1 ≤ m) (hk : 2*k=(m-1)*j) :
    2*k+j=m*j ∧ (2*k+j)+(2*k)=(2*m-1)*j := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  simp only [Nat.add_one_sub_one] at *
  rw [hk]
  constructor
  · change t*j+j=(t+1)*j
    ring
  · have ht : 2*(t+1)-1=2*t+1 := by omega
    rw [ht]
    ring
end Triangle126
