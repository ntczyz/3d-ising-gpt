import FirstJet130
import MinCut130
import PairBox130
import Ramify130

namespace CubicFirst130
open scoped BigOperators
open CubicBranch130
noncomputable section

theorem first (k : Nat) (hk : k≤6) : coeff k=if k=6 then 4 else 0 :=
  FirstJet130.matched MinCut130.row_first
    (fun w hw hs => PairBox130.infinite w hw (hs.le.trans (by norm_num))) k hk

def D := PowerSeries.mk (fun k => (coeff k : ℂ))
theorem through (k : Nat) (hk : k≤6) :
    PowerSeries.coeff ℂ k D=if k=6 then 4 else 0 := by
  simp only [D,PowerSeries.coeff_mk,first k hk]
  split <;> norm_num

theorem nonzero_relation_excluded (n : Nat) (b : Nat → Fin 6 → ℂ)
    (ann : Ramify130.value D n b=0) : ∀ t<n,∀ i,b t i=0 :=
  Ramify130.order_six D
    (fun j h => (through j h.le).trans (if_neg (Nat.ne_of_lt h)))
    (by rw [through 6 le_rfl,if_pos rfl]; norm_num) n b ann

theorem correlation_polynomials (B : Fin 6 → Polynomial ℂ)
    (ann : (∑ i : Fin 6, PowerSeries.X^i.val *
      (B i).eval₂ (PowerSeries.C ℂ) (1-D))=0) : ∀ i,B i=0 := by
  have six : PowerSeries.coeff ℂ 6 D≠0 := by rw [through 6 le_rfl,if_pos rfl]; norm_num
  apply Ramify130.correlation_independent D (fun h => six (by rw [h,map_zero])) _ B ann
  exact fun j h => (through j h.le).trans (if_neg (Nat.ne_of_lt h))

theorem leading_remainder (w : ℂ) (hw : ‖w‖≤JetDisk130.radius) :
    ‖(∑' k : Nat,(coeff k:ℂ)*w^k)-4*w^6‖ ≤ (‖w‖/JetDisk130.radius)^7*(2/25) := by
  have e : (∑ k ∈ Finset.range 7,(coeff k:ℂ)*w^k)=4*w^6 := by
    rw [Finset.sum_eq_single_of_mem 6 (by decide)]
    · rw [first 6 le_rfl,if_pos rfl]; norm_num
    · intro j hj ne
      have h := Finset.mem_range.mp hj
      rw [first j (by omega),if_neg ne]; simp
  simpa only [e] using cutoff w hw 7
end
end CubicFirst130
