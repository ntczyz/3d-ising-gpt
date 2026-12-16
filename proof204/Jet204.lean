import Lower204

namespace Rim204
open Finset PowerSeries
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] {f : Rows F} {B : ℕ → F}

/-- B k is the coefficient k places below the top of the even row.
    No information is assumed on the lower part or any odd row
    except the global quadratic cap. -/
structure Band (f : Rows F) (B : ℕ → F) : Prop where
  upper : quadratic f
  stable : ∀ r k : ℕ, k < r → (coeff _ (2*r) f).coeff (r^2-k) = B k

/-- Action of (V d_V)^a (4 Q d_Q - (V d_V)^2)^b at V-degree m. -/
def jetRow (p : Polynomial F) (m a b : ℕ) : Polynomial F :=
  ∑ t ∈ range (p.natDegree+1), Polynomial.monomial t
    ((m:F)^a * (4*(t:F)-(m:F)^2)^b * p.coeff t)

def jet (f : Rows F) (a b : ℕ) : Rows F :=
  PowerSeries.mk fun m => jetRow (coeff _ m f) m a b

theorem coeff_jet (p : Polynomial F) (m a b t : ℕ) :
    (jetRow p m a b).coeff t =
      (m:F)^a * (4*(t:F)-(m:F)^2)^b * p.coeff t := by
  simp only [jetRow,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial,
    sum_ite_eq',mem_range]
  split
  · rfl
  · rename_i h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

theorem jet_upper (h : quadratic f) (a b : ℕ) : quadratic (jet f a b) := by
  intro m
  refine le_trans (Nat.mul_le_mul_left 4 ?_) (h m)
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro t ht
  rw [jet,coeff_mk,coeff_jet,Polynomial.coeff_eq_zero_of_natDegree_lt ht,mul_zero]

theorem rim_jet (h : Band f B) (a b r k : ℕ) (hk : k < r) :
    (coeff _ (2*r) (jet f a b)).coeff (r^2-k) =
      (2*(r:F))^a * (-4*(k:F))^b * B k := by
  have le : k ≤ r^2 := hk.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) r)
  rw [jet,coeff_mk,coeff_jet,h.stable _ _ hk,Nat.cast_sub le,Nat.cast_pow,
      Nat.cast_mul,Nat.cast_ofNat]
  rw [show 4 * ((r:F)^2 - (k:F)) - (2 * (r:F))^2 = -4 * (k:F) by ring]

def scan (B : ℕ → F) (A : Polynomial F) (b k D : ℕ) : F :=
  ∑ j ∈ range (D+1), A.coeff j * (-4*((k+j:ℕ):F))^b * B (k+j)

/-- The Q^j shift reads deficit k+j, not k-j. -/
theorem read_product (h : Band f B) (A : Polynomial F) (a b r k D : ℕ)
    (hD : A.natDegree ≤ D) (hr : k+D < r) :
    (A * coeff _ (2*r) (jet f a b)).coeff (r^2-k) =
      (2*(r:F))^a * scan B A b k D := by
  let z := coeff _ (2*r) (jet f a b)
  have cap := Nat.le_self_pow (by decide : 2 ≠ 0) r
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => A.coeff i * z.coeff j)]
  have le : D+1 ≤ (r^2-k).succ := by omega
  rw [← sum_subset (range_mono le) (by
    intro j _ hj
    rw [mem_range] at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < j), zero_mul])]
  rw [scan,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  dsimp only [z]
  rw [Nat.sub_sub,rim_jet h a b r (k+j) (by omega)]
  ring

#print axioms coeff_jet
#print axioms jet_upper
#print axioms rim_jet
#print axioms read_product
end
end Rim204
