import Graph218
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.PowerSeries.Inverse
set_option autoImplicit false
namespace Cumulant218
open Finset
variable {V R : Type} [DecidableEq V] [Fintype V] [CommRing R]

def spin (R : Type) [CommRing R] (b : Bool) : R := if b then 1 else -1
def observable (R : Type) [CommRing R] (s : V→ℕ) (σ : V→Bool) :=
  ∏ v,spin R (σ v)^s v

def factor (G : List (Wire V R)) (σ : V→Bool) : R :=
  match G with
  | [] => 1
  | e::l => (1+e.t*(spin R (σ e.x)*spin R (σ e.y)))*factor l σ

-- Extend the independent-spin averaging argument of GraphSources105.average.
theorem vacuum (s : V→ℕ) :
    (∑ σ:V→Bool, observable R s σ)=(2:R)^Fintype.card V * initial V R s := by
  classical
  have prod := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Bool))
    (fun v b => spin R b^s v)
  simp only [Fintype.piFinset_univ] at prod
  unfold observable
  rw [←prod]
  have localSum (v : V) : (∑ b : Bool, spin R b ^ s v) =
      if s v%2=0 then 2 else 0 := by
    rw [Fintype.sum_bool]
    by_cases h : Even (s v)
    · simp [spin,h.neg_one_pow,Nat.even_iff.mp h]
      ring
    · have odd := Nat.odd_iff_not_even.mpr h
      simp [spin,odd.neg_one_pow,←Nat.even_iff,h]
  simp_rw [localSum]
  unfold initial
  split_ifs with h
  · simp [h]
  · push_neg at h
    obtain ⟨v,hv⟩ := h
    rw [mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

theorem endpoint_pair (e : Wire V R) (s : V→ℕ) (σ : V→Bool) :
    observable R (port e.x+port e.y+s) σ=
    spin R (σ e.x)*spin R (σ e.y)*observable R s σ := by
  simp only [observable,port,Pi.add_apply,pow_add,prod_mul_distrib]
  simp [apply_ite]

theorem isingIdentity (G : List (Wire V R)) (s : V→ℕ) :
    (∑ σ:V→Bool,observable R s σ * factor G σ)=(2:R)^Fintype.card V *table G s := by
  induction G generalizing s with
  | nil => simpa only [factor,mul_one,table] using (vacuum (R:=R) s)
  | cons e G ih =>
    simp only [table]
    rw [mul_add,mul_left_comm (2^Fintype.card V) e.t,
      ←ih s,←ih (port e.x+port e.y+s),mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro σ _
    rw [factor,endpoint_pair]
    ring

#print axioms vacuum
#print axioms endpoint_pair
#print axioms isingIdentity
end Cumulant218
