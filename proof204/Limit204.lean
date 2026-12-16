import Box204
import Mixed204

/- Coefficientwise thermodynamic limits. Only limits in a Hausdorff
   coefficient field are used. No interchange of an infinite sum and a
   temperature derivative is postulated. -/
namespace Rim204
open PowerSeries MovingPole148 Filter
open scoped Topology
noncomputable section

def cubeAt (F : Type*) [Field F] (n m a : ℕ) : F :=
  let L := n+1
  (coeff _ m (logSeries (three F L L L))).coeff a / ((L:F)*((L:F)*L))

def planeAt (F : Type*) [Field F] (n m a : ℕ) : F :=
  let L := n+1
  (coeff _ m (logSeries (two F L L))).coeff a / ((L:F)*L)

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [T2Space F]
variable {f : Rows F} {B : ℕ → F}

/-- Low-temperature plus pressure after removal of the all-plus background. -/
def LimitPressure (f : Rows F) : Prop :=
  ∀ m a, Tendsto (fun n => cubeAt F n m a) atTop (𝓝 ((coeff _ m f).coeff a))

/-- Only the near-square planar limits, not a formula for the full
    square-lattice pressure in a field. -/
def PlanarLimit (B : ℕ → F) : Prop :=
  ∀ r k, k < r → Tendsto (fun n => planeAt F n (2*r) (r^2-k)) atTop (𝓝 (B k))

theorem limit_band (hc : LimitPressure f) (hp : PlanarLimit B) : Band f B where
  upper := by
    intro m
    by_contra! h
    let a := (coeff _ m f).natDegree
    have pos : 0 < a := by dsimp [a]; omega
    have off : ∀ n, cubeAt F n m a = 0 := by
      intro n
      have le := log_upper (three_good F (n+1) (n+1) (n+1)) m
      dsimp only [cubeAt]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [a]; omega),zero_div]
    have t := hc m a
    simp_rw [off] at t
    have eq : (coeff _ m f).coeff a = 0 := tendsto_nhds_unique t tendsto_const_nhds
    have bad : coeff _ m f = 0 := Polynomial.leadingCoeff_eq_zero.mp eq
    exact (ne_of_gt pos) (by simp [a,bad])
  stable := by
    intro r k hk
    have per (n) : cubeAt F n (2*r) (r^2-k) = planeAt F n (2*r) (r^2-k) :=
      normalized_band F (n+1) (n+1) (n+1) r k (by omega) hk
    have t := hc (2*r) (r^2-k)
    simp_rw [per] at t
    exact tendsto_nhds_unique t (hp r k hk)

theorem no_mixed_relation {m n : ℕ} (hc : LimitPressure f) (hp : PlanarLimit B)
    (hn : NoRec B) (p : Temp186.Relation (Polynomial F) (Fin m × Fin n))
    (hb : Temp186.bounded (gauge F) p) (live : ∃ w, ev w p ≠ 0) :
    ev (mixed f m n) p ≠ 0 :=
  independent (limit_band hc hp) hn p hb live

#print axioms limit_band
#print axioms no_mixed_relation
end
end Rim204
