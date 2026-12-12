import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-! A polynomial differential relation uses only finitely many variables.
    These variables may stand for any mixed Euler derivatives of any finite
    list of observables. Coefficients may themselves be formal series. -/
namespace MovingPole148
open Finset PowerSeries
open scoped BigOperators
noncomputable section

inductive Expr (R I : Type*) where
  | con (c : R)
  | var (i : I)
  | add (p q : Expr R I)
  | mul (p q : Expr R I)

variable {R I : Type*} [CommRing R]
def ev (x : I → R) : Expr R I → R
  | .con c => c
  | .var i => x i
  | .add p q => ev x p + ev x q
  | .mul p q => ev x p * ev x q

def direction (x v : I → R) : Expr R I → R
  | .con _ => 0
  | .var i => v i
  | .add p q => direction x v p + direction x v q
  | .mul p q => direction x v p * ev x q + ev x p * direction x v q

theorem expand (x v : I → R) (a : R) (p : Expr R I) :
    ∃ r : R, ev (fun i => x i - a*v i) p =
      ev x p - a*direction x v p + a^2*r := by
  induction p with
  | con c => exact ⟨0,by simp [ev,direction]⟩
  | var i => exact ⟨0,by simp [ev,direction]⟩
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s,by rw [ev,hr,hs,direction,ev]; ring⟩
  | mul p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    refine ⟨r*ev x q + ev x p*s + direction x v p*direction x v q -
        a*(r*direction x v q+direction x v p*s)+a^2*r*s, ?_⟩
    rw [ev,hr,hs,direction,ev]
    ring

variable [Fintype I] [DecidableEq I]
def grad (x : I → R) (p : Expr R I) (i : I) :=
  direction x (fun j => if i=j then 1 else 0) p

theorem gradient (x v : I → R) (p : Expr R I) :
    direction x v p = ∑ i, grad x p i * v i := by
  unfold grad
  induction p with
  | con => simp [direction]
  | var j => simp [direction,ite_mul]
  | add p q hp hq => simp only [direction,hp,hq,add_mul,sum_add_distrib]
  | mul p q hp hq =>
    simp only [direction,hp,hq,add_mul,sum_add_distrib,sum_mul,mul_sum]
    apply congrArg₂ (·+·) <;> apply sum_congr rfl <;> intros <;> ring

variable {K : Type*} [CommRing K]

theorem initial_product (s v : PowerSeries K) (d : ℕ)
    (h : ∀ m < d, coeff K m s = 0) :
    coeff K d (s*v) = coeff K d s * coeff K 0 v := by
  rw [coeff_mul, sum_eq_single (d,0)]
  · rintro ⟨i,j⟩ hm ne
    rw [mem_antidiagonal] at hm
    have hlt : i<d := by
      change i+j = d at hm
      by_contra h'
      exact ne (Prod.ext (by simp; omega) (by simp; omega))
    simp [h i hlt]
  · simp

-- Even though the relation is nonlinear, only the first unknown
-- coefficient can contribute to this order, including all mixed jets.
theorem first_pole_equation (p : Expr (PowerSeries K) I)
    (f v : I → PowerSeries K) (N d : ℕ) (hd : d<N)
    (rel : ev f p = 0) (lo : ∀ i, ∀ m<d, coeff K m (grad f p i) = 0) :
    coeff K (d+N) (ev (fun i => f i-X^N*v i) p) +
      ∑ i, coeff K d (grad f p i)*coeff K 0 (v i) = 0 := by
  obtain ⟨r,hr⟩ := expand f v (X^N) p
  rw [hr,rel,zero_sub,← pow_mul,map_add,map_neg,coeff_X_pow_mul,
        coeff_X_pow_mul', if_neg (by omega),add_zero,gradient,map_sum]
  simp_rw [initial_product _ _ d (lo _)]
  ring

#print axioms expand
#print axioms gradient
#print axioms initial_product
#print axioms first_pole_equation
end
end MovingPole148
