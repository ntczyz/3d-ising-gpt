import Contrast164Log
import Mathlib.LinearAlgebra.Matrix.ToLin
open Tile148 Finset Real Matrix
open scoped BigOperators
noncomputable section
namespace Contrast164
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {k : ℕ}

def tile (v : ℝ) (x y : Bool) := if x=false ∧ y=false then 1+v else 1
def adj (v : ℝ) (x y : Bool) := (if x=y then (if x then 1+v else 1) else -1) / v

def toggles (i j : Fin k) (x y : Bool) : Config (Fin k) :=
  fun t => if t=i then x else if t=j then y else false

def rise (K : ℝ) (k : ℕ) := tanh (2*K)^(4*k+8)

theorem strip_pair (K : ℝ) {i j : Fin k} (h : i ≠ j) (x y : Bool) :
    strip K k (toggles i j x y) = tile (rise K k) x y := by
  have p : (∀ t, toggles i j x y t=false) ↔ x=false ∧ y=false := by
    constructor
    · intro e
      exact ⟨by simpa [toggles] using e i,by simpa [toggles,h.symm] using e j⟩
    · rintro ⟨rfl,rfl⟩ t
      simp [toggles]
  simp [strip_exact,p,tile,rise]

theorem nonzero {K : ℝ} (h : K ≠ 0) (k : ℕ) : rise K k ≠ 0 := by
  intro e
  have p := strict h k
  change 0 < log (1+rise K k) at p
  simp [e] at p

theorem single {v : ℝ} (h : v ≠ 0) (x z : Bool) :
    (∑ y, adj v x y * tile v y z) = if x=z then 1 else 0 := by
  cases x <;> cases z <;> norm_num [Fintype.sum_bool,adj,tile] <;> field_simp
  ring

def power (I : Type*) [Fintype I] (f : Bool → Bool → ℝ) : Matrix (Config I) (Config I) ℝ :=
  Matrix.of fun x y => ∏ i, f (x i) (y i)

theorem inverse {v : ℝ} (h : v ≠ 0) : power I (adj v) * power I (tile v) = 1 := by
  ext x z
  simp only [Matrix.mul_apply,power,Matrix.of_apply,Matrix.one_apply,← Finset.prod_mul_distrib]
  have s := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset Bool))
    (fun i y => adj v (x i) y * tile v y (z i))
  rw [Fintype.piFinset_univ] at s
  rw [←s]
  simp only [single h]
  by_cases he : x=z
  · subst z
    simp
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem factor_bound {v : ℝ} (h : v ≠ 0)
    (A : Matrix (Config I) J ℝ) (B : Matrix J (Config I) ℝ)
    (e : A*B=power I (tile v)) : 2^Fintype.card I ≤ Fintype.card J := by
  have inj : Function.Injective B.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x z
    have bz : B.mulVec x=0 := z
    have eq : power I (adj v) * (A*B) = 1 := by rw [e,inverse h]
    rw [←Matrix.one_mulVec x,←eq,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,bz,
        Matrix.mulVec_zero,Matrix.mulVec_zero]
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simpa [FiniteDimensional.finrank_fintype_fun_eq_card,Config,Fintype.card_fun] using dim

theorem many {K : ℝ} (h : K ≠ 0) {i j : Fin k} (sep : i ≠ j)
    (P Q : Config I → ℝ) (p : ∀ x, P x ≠ 0) (q : ∀ y, Q y ≠ 0)
    (L R : J → Config I → ℝ)
    (e : ∀ x y : Config I,
      (P x * Q y) * (∏ t, strip K k (toggles i j (x t) (y t))) = ∑ s, L s x * R s y) :
    2^Fintype.card I ≤ Fintype.card J := by
  apply factor_bound (nonzero h k)
    (Matrix.of fun x s => L s x / P x) (Matrix.of fun s y => R s y / Q y)
  ext x y
  simp only [Matrix.mul_apply,Matrix.of_apply,power,div_mul_div_comm,←Finset.sum_div]
  rw [←e]
  simp only [strip_pair K sep]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (p x) (q y))

#print axioms strip_pair
#print axioms nonzero
#print axioms inverse
#print axioms factor_bound
#print axioms many
end Contrast164
