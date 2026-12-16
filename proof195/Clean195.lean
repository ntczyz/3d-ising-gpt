import Sweep195
/-! Each possible equation for S yields a genuine equation for H with
the very same (temperature exponent, layer exponent) support. -/
namespace Clean195
open PowerSeries Finset Apply194 Euler195 Sweep195
open scoped BigOperators
noncomputable section
variable {B A : Type*} [CommRing B] [Field A] (e : PowerSeries B →+* A)

abbrev base := e.comp (C B)
def wt (q : Pair) : PowerSeries A :=
  C A ((e X)^q.1*((e X)^(-3:ℤ))^q.2)*X^q.1
def operate (E : Finset Pair) (P : Pair → Polynomial B) (f : PowerSeries A) :=
  ∑ q ∈ E,wt e q*act (base e) (P q) f

def scale : A := ((e X)⁻¹)^2 * (-3)
theorem monomial : alpha e=C A (scale e)*X := by
  rw [scale,alpha,Chart194.leading,map_mul,map_pow,map_neg,map_ofNat,mul_assoc]

theorem shifted (p : Polynomial B) (f : PowerSeries A) :
    act (base e) (delta p) ((alpha e)^2*f)=(alpha e)^2*act (base e) p f := by
  rw [monomial,mul_pow,←map_pow,translate,delta,Nat.cast_ofNat,uncancel]

theorem killed (E : Finset Pair) (P : Pair → Polynomial B) (q : Pair) (hq : q ∈ E) :
    act (base e) (cleaned E P q) (alpha e)=0 := by
  rw [monomial,←pow_one (X : PowerSeries A),on_term,Nat.cast_one,at_one E P q hq]
  simp

theorem total (E : Finset Pair) (P : Pair → Polynomial B) (f : PowerSeries A) :
    operate e E (cleaned E P) (alpha e-(alpha e)^2*f)=
    -act (base e) (sweep B E) ((alpha e)^2*operate e E P f) := by
  unfold operate
  rw [Finset.mul_sum,Euler195.eval_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [act_sub,killed e E P q hq,zero_sub,mul_neg]
  rw [mul_left_comm ((alpha e)^2) (wt e q),wt,translate,cleaned,
      act_mul,shifted]

theorem clean_operator (E : Finset Pair) (P : Pair → Polynomial B) (f : PowerSeries A)
    (h : operate e E P f=0) :
    operate e E (cleaned E P) (alpha e-(alpha e)^2*f)=0 := by
  rw [total,h,mul_zero]
  ext n
  simp [at_n]

#print axioms monomial
#print axioms shifted
#print axioms killed
#print axioms total
#print axioms clean_operator
end
end Clean195
