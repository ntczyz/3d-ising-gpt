import PairMonodromy136
/-! Lift a differential relation on a quotient, even if its denominator
becomes a nonunit upon specialization. The derivative field may be scaled,
so both the ordinary and the Euler operator are covered. -/
namespace Quotient194
open PowerSeries
open scoped BigOperators
noncomputable section
variable {R A : Type*} [CommRing R] [CommRing A]

def step (v g : PowerSeries R) := v * derivative R g

def iter (v g : PowerSeries R) : ℕ → PowerSeries R
  | 0 => g
  | n+1 => step v (iter v g n)

def numerator (v q b : PowerSeries R) : ℕ → PowerSeries R
  | 0 => b
  | n+1 => q*step v (numerator v q b n) -
    ((n:PowerSeries R)+1)*step v q*numerator v q b n

theorem commute (f : R →+* A) (v h : PowerSeries R) :
    map f (step v h) = step (map f v) (map f h) := by
  rw [step,map_mul,PairMonodromy136.map_deriv,step]

theorem leibniz (v q h : PowerSeries R) (n : ℕ) :
    step v (q^(n+1)*h) =
      q^(n+1)*step v h+((n:PowerSeries R)+1)*q^n*step v q*h := by
  unfold step
  rw [Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem clear (v q b h : PowerSeries R) (hb : b=q*h) (n : ℕ) :
    numerator v q b n=q^(n+1)*iter v h n := by
  induction n with
  | zero => simpa [numerator,iter] using hb
  | succ n ih =>
    rw [numerator,ih,leibniz,iter,pow_succ q (n+1),pow_succ q n]
    ring

theorem push (f : R →+* A) (v q b : PowerSeries R) (n : ℕ) :
    map f (numerator v q b n) = numerator (map f v) (map f q) (map f b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numerator,map_sub,map_mul,map_mul,map_mul,map_add,map_natCast,map_one,
      commute,commute,ih,numerator]

theorem mapped (f : R →+* A) (v q b : PowerSeries R) (h : PowerSeries A)
    (hb : map f b=map f q*h) (n : ℕ) :
    map f (numerator v q b n) = (map f q)^(n+1)*iter (map f v) h n := by
  rw [push,clear _ _ _ _ hb]

theorem inj_series (f : R →+* A) (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro x y h
  ext n
  apply hf
  rw [←coeff_map,←coeff_map,h]

#print axioms PairMonodromy136.map_deriv
#print axioms commute
#print axioms leibniz
#print axioms clear
#print axioms push
#print axioms mapped
#print axioms inj_series
end
end Quotient194
