import Perron172
import Modes171Dual
open Gate165 Modes171 Finset Classical
open scoped BigOperators
noncomputable section
namespace Perron172
variable {I : Type} [Fintype I] [LinearOrder I]

theorem restriction (H : Finset (State I)) (c : closed H) (f : Tensor I) (t : State I) :
    (2:ℝ)^Fintype.card I * (∑ x ∈ H,chi t x*f x)=
      ∑ k,walsh f k * (if annihilator H (xorState t k) then (H.card:ℝ) else 0) := by
  have e (x : State I) :
      (2:ℝ)^Fintype.card I * (chi t x*f x) =
        ∑ k,walsh f k*chi x (xorState t k) := by
    rw [mul_left_comm,←Gate165.inverse,mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    rw [chi_sym x (xorState t k),mul_chi,chi_sym x k];ring
  rw [mul_sum]
  simp only [e]
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => by rw [←mul_sum,project H c])

theorem preserved (H : Finset (State I)) (c : closed H) (u : H.Nonempty)
    (f : Tensor I) (t : State I) (nn : ∀ k,0≤walsh f k) (h : 0<walsh f t) :
    0 < ∑ x ∈ H,chi t x*f x := by
  have e : annihilator H (xorState t t) := by
    intro y _
    have a : xorState t t=nilState I := by funext i; simp [xorState,nilState]
    rw [a,chi]
    simp [sign,occupied,nilState]
  apply pos_of_mul_pos_right _ (show 0≤(2:ℝ)^Fintype.card I by positivity)
  rw [restriction H c]
  refine sum_pos' (fun k _ => mul_nonneg (nn k) ?_) ⟨t,mem_univ _,?_⟩
  · split <;> positivity
  · rw [if_pos e]
    exact mul_pos h (Nat.cast_pos.mpr (card_pos.mpr u))

theorem required (T : State I → State I → ℝ) (L : ℝ) (f : Tensor I)
    (h : top T L) (eig : ∀ i,act T (walsh f) i=L*walsh f i)
    (nn : ∀ i j,0≤T i j) (a : State I) (p : 0<walsh f a)
    (reach : ∀ j,0<T a j ∨ walsh f j=0) (H : Finset (State I)) (c : closed H)
    (u : H.Nonempty) (t : State I) (r : 0<T t a) :
    0 < ∑ x ∈ H,chi t x*f x :=
  preserved H c u f t (extremal h eig nn a p reach) (support h eig nn a p reach r)

#print axioms restriction
#print axioms preserved
#print axioms required
end Perron172
