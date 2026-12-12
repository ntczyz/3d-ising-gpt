import Pauli149Sandwich
import Pauli149Moment
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def mixture (z : Config I) (w : Label I → ℝ) : Mat I :=
    ∑ i, w i • colored z i

def leftMode (t : ℝ) (E : Finset (I × I)) (ρ : ℝ) (w : Label I → ℝ) : Prop :=
    ∀ j, (∑ i, coef t E i j * w i) = ρ*w j

theorem mixture_mode (t : ℝ) (ht : 0<t) (lt : t<1)
    (E : Finset (I × I)) (z : Config I) (hz : ∀ e ∈ E, z e.1 ≠ z e.2)
    (ρ : ℝ) (w : Label I → ℝ) (p : leftMode t E ρ w) :
    back t E * mixture z w * forward t E = ρ • mixture z w := by
  have h (e : I × I) (he : e ∈ E) : pair z e = -1 := by
    have d := hz e he
    cases a : z e.1 <;> cases b : z e.2 <;> norm_num [pair,spin,a,b] at d ⊢
  simp only [mixture,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
     grouped _ ht lt E z h,smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←p j, sum_smul]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]

theorem y_mixture (q : ℝ) (E : Finset (I × I)) (z : Config I) (w : Label I → ℝ) :
    Y q E z (mixture z w) = ∑ i, w i • dressedColor z i (halfInv q E) := by
  simp only [mixture,Y,colored,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    dressedColor,dressed,shifted]

theorem y_smul (q : ℝ) (E : Finset (I × I)) (z : Config I) (r : ℝ) (O : Mat I) :
    Y q E z (r • O) = r • Y q E z O := by
  simp only [Y,Matrix.mul_smul,Matrix.smul_mul]

theorem eigen_sandwich (t q : ℝ) (ht : 0<t) (lt : t<1)
    (hq : 0<q) (hc : compatible q t)
    (E : Finset (I × I)) (z : Config I) (hz : ∀ e ∈ E, z e.1 ≠ z e.2)
    (ρ : ℝ) (w : Label I → ℝ) (p : leftMode t E ρ w) :
    T t q E * Y q E z (mixture z w) * T t q E =
      (t ^ Fintype.card I * ρ) • Y q E z (mixture z w) := by
  have h := congrArg (fun X : Mat I => (t^Fintype.card I) • X)
    (sandwich t q ht.ne' hq hc E z hz (mixture z w))
  dsimp only at h
  rw [mixture_mode _ ht lt E z hz ρ w p,y_smul,smul_smul,smul_smul,inv_pow,
    mul_inv_cancel (pow_ne_zero _ ht.ne'),one_smul] at h
  exact h.symm

theorem sandwich_on_vector (A W : Mat I) (α β : ℝ) (ha : α ≠ 0)
    (Ω : Config I → ℝ) (top : ∀ x, act x Ω A = α*Ω x) (e : A*W*A=β • W)
    (x : Config I) :
    act x (fun y => act y Ω W) A = β/α * act x Ω W := by
  have h := congrArg (act x Ω) e
  rw [act_product,act_smul] at h
  simp_rw [top] at h
  have k : act x (fun y => α * Ω y) (A * W) = α * act x Ω (A * W) := by
    simp only [act,mul_sum,mul_left_comm]
  rw [k,act_product] at h
  rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm _ α]
  exact h

def probe (q : ℝ) (E : Finset (I × I)) (z : Config I) (w : Label I → ℝ)
    (Ω : Config I → ℝ) (x : Config I) := act x Ω (Y q E z (mixture z w))

theorem probe_mode (t q : ℝ) (ht : 0<t) (lt : t<1)
    (hq : 0<q) (hc : compatible q t)
    (E : Finset (I × I)) (z : Config I) (hz : ∀ e ∈ E, z e.1 ≠ z e.2)
    (ρ : ℝ) (w : Label I → ℝ) (p : leftMode t E ρ w)
    (α : ℝ) (ha : 0<α) (Ω : Config I → ℝ)
    (top : ∀ x, act x Ω (T t q E) = α*Ω x)
    (ho : ∀ x, 0<Ω x) (hn : ∀ i, 0≤w i) (hw : ∃ i, 0<w i) :
    0 < parity z * probe q E z w Ω plus ∧
      ∀ x, act x (probe q E z w Ω) (T t q E) =
        (t^Fintype.card I * ρ / α) * probe q E z w Ω x := by
  constructor
  · obtain ⟨i,hi⟩ := hw
    unfold probe
    rw [y_mixture]
    exact positive_mixture z id (halfInv q E) Ω
      (fun x => inv_pos.mpr (half_pos q hq E x)) ho univ w
      (fun j _ => hn j) ⟨i,mem_univ _,hi⟩
  · exact sandwich_on_vector (T t q E) _ α _ ha.ne' Ω top
      (eigen_sandwich t q ht lt hq hc E z hz ρ w p)

#print axioms mixture_mode
#print axioms y_mixture
#print axioms eigen_sandwich
#print axioms probe_mode
end
end Pauli149
