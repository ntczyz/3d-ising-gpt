import Chart194
/-! Start from the unscaled Laurent weights of the original operator.
A is any field receiving B[[u]] injectively. There is no evaluation at u=0
on A. The original reciprocal identity is taken in A[[x]]. -/
namespace Apply194
open Quotient194 Floor194 Chart194 PowerSeries Finset
open scoped BigOperators
noncomputable section
variable {B A I : Type*} [CommRing B] [IsDomain B] [CharZero B] [Field A]
variable [DecidableEq I]

def raw (e : PowerSeries B →+* A) (s : Finset (Tag I)) (c : Tag I → B) (i : I) :
    PowerSeries A :=
  ∑ p ∈ s, if p.1=i then
    C A (e (C B (c p)) * (e X)^p.2.1 * ((e X)^(-3:ℤ))^p.2.2) * X^p.2.1 else 0

theorem shift (u : A) (nz : u≠0) (k j : ℕ) (m : ℤ) (low : m≤(k:ℤ)-3*j) :
    u^((k:ℤ)-3*j-m).toNat=u^(-m)*u^k*(u^(-3:ℤ))^j := by
  rw [←zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr low)]
  have h : (k:ℤ)-3*j-m=(-m+k)+(-3:ℤ)*j := by omega
  rw [h,zpow_add₀ nz,zpow_add₀ nz,zpow_mul,zpow_natCast,zpow_natCast]

theorem u_ne (e : PowerSeries B →+* A) (inj : Function.Injective e) : e X≠0 := by
  intro h
  exact X_ne_zero (inj (h.trans (map_zero e).symm))

theorem scale_row (e : PowerSeries B →+* A) (inj : Function.Injective e)
    (s : Finset (Tag I)) (m : ℤ) (c : Tag I → B) (i : I)
    (low : ∀ p∈s,m≤weight p) :
    map e (row s m c i)=C A ((e X)^(-m))*raw e s c i := by
  unfold row raw
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases a : p.1=i
  · rw [if_pos a,if_pos a,map_mul,map_C,map_pow,map_X,digit,map_mul,map_pow,
      weight,shift (e X) (u_ne e inj) _ _ _ (low p hp)]
    simp only [map_mul]
    ring
  · simp [a]

def alpha (e : PowerSeries B →+* A) : PowerSeries A :=
  C A ((e X)⁻¹)^2 * leading A

theorem factor (e : PowerSeries B →+* A) (inj : Function.Injective e) :
    (C A (e X))^2*alpha e=leading A := by
  rw [alpha,←mul_assoc,←mul_pow,←map_mul,mul_inv_cancel (u_ne e inj),map_one,
    one_pow,one_mul]

theorem reciprocal (e : PowerSeries B →+* A) (inj : Function.Injective e)
    (r : PowerSeries (PowerSeries B)) (S : PowerSeries A)
    (ps : (alpha e+map e r)*S=1) :
    map e (leading (PowerSeries B)*r)=map e (scaled r)*(alpha e-(alpha e)^2*S) := by
  have h : map e (leading (PowerSeries B))=(C A (e X))^2*alpha e := by
    rw [factor e inj]
    simp [leading]
  rw [scaled,map_mul,map_add,map_mul,map_pow,map_C,h]
  calc
    _ = (C A (e X))^2*alpha e*(alpha e+map e r)-
        (C A (e X))^2*(alpha e)^2*((alpha e+map e r)*S) := by rw [ps]; ring
    _ = _ := by ring

theorem transfer (e : PowerSeries B →+* A) (inj : Function.Injective e)
    (r : PowerSeries (PowerSeries B)) (S : PowerSeries A)
    (ps : (alpha e+map e r)*S=1)
    (d : ℕ) (s : Finset (Tag (Fin (d+1)))) (c : Tag (Fin (d+1)) → B)
    (live : s.Nonempty) (nc : ∀ p∈s,c p≠0)
    (relation : ∑ i, raw e s c i*iter X (alpha e-(alpha e)^2*S) i.val=0) :
    ∃ p : Fin (d+1) → Polynomial B, (∃ i,p i≠0) ∧
      ∑ i, (p i:PowerSeries B)*iter X (sp B r) i.val=0 := by
  apply cubic e inj r _ (reciprocal e inj r S ps) d s c live nc
  intro m low _
  simp only [scale_row e inj s m c _ low,mul_assoc,←Finset.mul_sum,relation,mul_zero]

#print axioms shift
#print axioms u_ne
#print axioms scale_row
#print axioms factor
#print axioms reciprocal
#print axioms transfer
end
end Apply194
