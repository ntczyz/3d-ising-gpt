import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
open Finset
open scoped BigOperators
noncomputable section
namespace Perron172
variable {I : Type} [Fintype I]

def act (T : I → I → ℝ) (w : I → ℝ) (i : I) := ∑ j,T i j * w j
def form (T : I → I → ℝ) (w : I → ℝ) := ∑ i,w i * act T w i
def top (T : I → I → ℝ) (L : ℝ) := ∀ w,form T w ≤ L * ∑ i,w i^2

theorem extremal {T : I → I → ℝ} {L : ℝ} {w : I → ℝ}
    (h : top T L) (eig : ∀ i,act T w i=L*w i)
    (nonneg : ∀ i j,0≤T i j) (a : I) (p : 0<w a)
    (reach : ∀ j,0<T a j ∨ w j=0) :
    ∀ j,0≤w j := by
  let v := fun j => |w j|
  have s : ∑ i,∑ j,w i * (T i j * w j) = L * ∑ i,w i^2 := by
    rw [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [←mul_sum]
    change w i*act T w i=_
    rw [eig]
    ring
  have r := h v
  have z : ∀ j,v j ^2=w j^2 := fun _ => sq_abs _
  simp only [form,act,mul_sum,z] at r
  intro j
  by_contra! hj
  have t := (reach j).resolve_right hj.ne
  have weak (i k : I) :
      w i * (T i k * w k) ≤ v i*(T i k*v k) := by
    have d := le_abs_self (w i*(T i k*w k))
    rwa [abs_mul,abs_mul,abs_of_nonneg (nonneg i k)] at d
  have big : w a*(T a j*w j) < v a*(T a j*v j) := by
    dsimp only [v]
    rw [abs_of_pos p,abs_of_neg hj]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) t) p
  have c : (∑ i,∑ k,w i*(T i k*w k)) < ∑ i,∑ k,v i*(T i k*v k) := by
    apply sum_lt_sum (fun i _ => sum_le_sum (fun k _ => weak i k))
    exact ⟨a,mem_univ _,sum_lt_sum (fun k _ => weak a k) ⟨j,mem_univ _,big⟩⟩
  rw [s] at c
  exact (not_lt_of_ge r) (by simpa only [mul_sum] using c)

theorem support {T : I → I → ℝ} {L : ℝ} {w : I → ℝ}
    (h : top T L) (eig : ∀ i,act T w i=L*w i)
    (nonneg : ∀ i j,0≤T i j) (a : I) (p : 0<w a)
    (reach : ∀ j,0<T a j ∨ w j=0) {s : I} (r : 0<T s a) :
    0<w s := by
  have nn := extremal h eig nonneg a p reach
  apply lt_of_le_of_ne (nn s)
  intro e
  have b : 0 < act T w s := sum_pos' (fun i _ => mul_nonneg (nonneg s i) (nn i))
    ⟨a,mem_univ _,mul_pos r p⟩
  rw [eig,←e,mul_zero] at b
  exact lt_irrefl _ b

#print axioms extremal
#print axioms support
end Perron172
