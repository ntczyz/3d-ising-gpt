import Catalogue131

namespace BrickSum131
open scoped BigOperators
open PowerSeries
noncomputable section

def geom : PowerSeries ℝ := mk fun _ => 1

theorem geom_identity : (1-X)*geom=1 := by
  ext n
  rw [sub_mul,one_mul,map_sub]
  cases n with
  | zero => simp [geom,coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [geom,coeff_succ_X_mul,coeff_one]

theorem ramp (x a : Nat) :
    coeff ℝ a (X^x*geom^2)=((a+1-x:Nat):ℝ) := by
  rw [coeff_X_pow_mul']
  by_cases h : x≤a
  · rw [if_pos h,pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ (a-x)]
    simp only [geom,coeff_mk,one_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    congr 1
    omega
  · rw [if_neg h,show a+1-x=0 by omega,Nat.cast_zero]

def signedWeight : Nat → ℤ
  | 0 => 1
  | 1 => -5
  | 2 => 10
  | 3 => -10
  | 4 => 5
  | 5 => -1
  | _ => 0

theorem signs (d : Nat) : coeff ℝ d ((1-X)^5)=(signedWeight d:ℝ) := by
  have poly : ((1-X)^5:PowerSeries ℝ)=1 + C ℝ (-5)*X^1 + C ℝ 10*X^2 +
      C ℝ (-10)*X^3 + C ℝ 5*X^4 + C ℝ (-1)*X^5 := by
    norm_num only [map_neg,map_ofNat,map_one]
    ring
  rw [poly]
  simp only [map_add,coeff_C_mul,coeff_X_pow,coeff_one]
  by_cases small : d≤5
  · interval_cases d <;> norm_num [signedWeight]
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤d by omega)
    simp [signedWeight,show ∀ i : Nat,i≤5 → 6+e≠i by omega]

def combine (H : Nat) (f : Nat → Nat → Nat → ℝ) :=
  ∑ d∈Finset.antidiagonal H,(signedWeight d.1:ℝ)*
    ∑ c∈Finset.antidiagonal d.2,∑ b∈Finset.antidiagonal c.1,f b.1 b.2 c.2

theorem evaluation (H : Nat) (f g h : PowerSeries ℝ) :
    combine H (fun a b c => coeff ℝ a f * coeff ℝ b g * coeff ℝ c h) =
      coeff ℝ H ((1-X)^5*((f*g)*h)) := by
  rw [combine,coeff_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [signs,coeff_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [coeff_mul,Finset.sum_mul]

def multiplicity (x y z a b c : Nat) : ℝ := ((a+1-x)*(b+1-y)*(c+1-z):Nat)

theorem remove_surface (H x y z : Nat) :
    combine H (multiplicity x y z)=if x+y+z≤H then 1 else 0 := by
  have e := evaluation H (X^x*geom^2) (X^y*geom^2) (X^z*geom^2)
  simp only [ramp] at e
  have p : (1-X)^5*(X^x*geom^2*(X^y*geom^2)*(X^z*geom^2))
      = (X^(x+y+z):PowerSeries ℝ)*geom := by
    calc
      _ = ((1-X)*geom)^5*(X^(x+y+z)*geom) := by rw [pow_add,pow_add]; ring
      _ = _ := by rw [geom_identity,one_pow,one_mul]
  rw [p,coeff_X_pow_mul',geom,coeff_mk] at e
  change (combine H (fun a b c => (((a+1-x)*(b+1-y)*(c+1-z):Nat):ℝ)))=_
  simpa only [Nat.cast_mul] using e

theorem swap_sum {A : Type*} (S : Finset A) (v : A → Nat → Nat → Nat → ℝ) (H : Nat) :
    combine H (fun a b c => ∑ s∈S,v s a b c)=∑ s∈S,combine H (v s) := by
  unfold combine
  apply Eq.symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]

theorem factor (H : Nat) (f : Nat → Nat → Nat → ℝ) (w : ℝ) :
    combine H (fun a b c => f a b c*w)=combine H f*w := by
  unfold combine
  simp only [Finset.sum_mul,mul_assoc]

theorem finite_boxes (k H : Nat) (hk : (k+6)/4≤H) :
    combine H (fun a b c => coeff ℝ k (Linked131.F CubicSupport131.per (Place131.brick a b c))) =
      ∑ s∈Catalogue131.catalog k,Orbit131.weight k s := by
  simp only [Catalogue131.finite_formula]
  rw [swap_sum]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨ne,_,cutoff⟩ := Catalogue131.mem_catalog.mp hs
  simp only [Catalogue131.places,dif_pos ne,Place131.count]
  change combine H (fun a b c => multiplicity (Place131.span s ne Place131.X)
    (Place131.span s ne Place131.Y) (Place131.span s ne Place131.Z) a b c*Orbit131.weight k s) = _
  rw [factor,remove_surface,if_pos (by omega),one_mul]

end
end BrickSum131
