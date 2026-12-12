import Perron150
open Finset
open scoped BigOperators
noncomputable section
namespace Perron150
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {A : J → J → ℝ}

theorem symmetric (h : ∀ i j, A i j=A j i) (v w : J → ℝ) :
    bil A v w=bil A w v := by
  unfold bil
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h j i]
  ring

theorem perturb (h : ∀ i j, A i j=A j i) (v w : J → ℝ) (u : ℝ) :
    quad A (fun i => v i+u*w i) =
      quad A v + 2*u*bil A w v + u^2 * quad A w := by
  have k : quad A (fun i => v i+u*w i) =
      quad A v + u*bil A w v + u*bil A v w + u^2 * quad A w := by
    simp only [quad,bil,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [k,symmetric h v w]
  ring

theorem length_perturb (v : J → ℝ) (i : J) (u : ℝ) :
    len (fun j => v j+u*point i j) = len v + 2*u*v i + u^2 := by
  have k : len (fun j => v j+u*point i j) =
      len v + 2*u*(∑ j, point i j*v j) + u^2*len (point i) := by
    simp only [len,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [k,show len (point i)=1 from (point_in i).2]
  simp [point,ite_mul]

theorem no_linear (a b : ℝ) (h : ∀ t : ℝ, 2*t*a ≤ t^2*b) : a=0 := by
  have g : 0 < |b|+1 := by positivity
  have e := h (a/(|b|+1))
  field_simp at e
  have eq := (div_le_div_iff g (pow_pos g 2)).mp e
  have f : 2*a*a*(|b|+1) ≤ a^2*b := by
    exact le_of_mul_le_mul_right (by rw [mul_assoc (2*a*a),←sq]; exact eq) g
  by_contra nz
  have a2 : 0 < a^2 := sq_pos_of_ne_zero nz
  have k := mul_le_mul_of_nonneg_left (le_abs_self b) a2.le
  nlinarith [mul_nonneg a2.le (abs_nonneg b)]

theorem eigen (h : ∀ i j, A i j=A j i) (hp : ∀ i j, 0<A i j)
    {v : J → ℝ} (hv : v ∈ feasible J)
    (peak : ∀ y ∈ feasible J, quad A y ≤ quad A v)
    (i : J) : ∑ j, A i j * v j = quad A v * v i := by
  have e : bil A (point i) v = ∑ j, A i j * v j := by
    unfold bil
    rw [sum_eq_single i]
    · simp [point]
    · intro j _ ne
      simp [point,Ne.symm ne]
    · simp
  apply sub_eq_zero.mp
  apply no_linear _ (quad A v - quad A (point i))
  intro u
  have z := bound hp peak (fun j => v j + u*point i j)
  rw [perturb h,length_perturb,e,show len v=1 from hv.2] at z
  linarith

theorem positive_pair (A : J → J → ℝ) (h : ∀ i j, A i j=A j i)
    (hp : ∀ i j, 0<A i j) (a : J) :
    ∃ (α : ℝ) (v : J → ℝ), 0 < α ∧ (∀ i, 0<v i) ∧
      (∑ i, v i*v i)=1 ∧ (∀ i, ∑ j, A i j*v j=α*v i) := by
  obtain ⟨v,hv,peak⟩ := attained A a
  have eig := eigen h hp hv peak
  have nn : ∀ i, 0 ≤ v i := hv.1.1
  have nz : ∃ i, 0 < v i := by
    by_contra! k
    have z : len v=0 := sum_eq_zero fun i _ =>
      show v i * v i = 0 from by rw [le_antisymm (k i) (nn i),mul_zero]
    exact zero_ne_one (z.symm.trans hv.2)
  obtain ⟨j,hj⟩ := nz
  have p (i : J) : 0 < quad A v*v i := by
    rw [←eig i]
    exact sum_pos' (fun k _ => mul_nonneg (hp _ _).le (nn _))
      ⟨j,mem_univ _,mul_pos (hp _ _) hj⟩
  have qa := pos_of_mul_pos_left (p j) hj.le
  exact ⟨quad A v,v,qa,fun i => pos_of_mul_pos_right (p i) qa.le,hv.2,eig⟩
#print axioms no_linear
#print axioms eigen
#print axioms positive_pair
end Perron150
