import Words156
/-! At width two and side length one, evaluate the symmetric cubic
at the only additional candidate energy allowed by a binary product. -/
noncomputable section
namespace Words157

def diagA (u : ℝ) := u^5+2*u^2+u
def crossB (u : ℝ) := u^4+u^3+u^2+u
def crossC (u : ℝ) := 2*u^3+2*u^2
def diagD (u : ℝ) := u^4+2*u^3+1
def unitR (u : ℝ) := u*(u^2-1)^2

def cubic (u x : ℝ) :=
  let a := diagA u
  let b := crossB u
  let c := crossC u
  let d := diagD u
  (x-u^2*a)*((x-d-c)*(x-a)-2*b^2) +
    2*u^2*b*((-b)*(x-a)-b*c) - u^2*c*(2*b^2+(x-d-c)*c)

def reduced (u q : ℝ) :=
  q^3*u^4-q^3*u^3-q^3*u^2+q^3*u-q^2*u^6+q^2*u^5-2*q^2*u^4-q^2*u^3-
    4*q^2*u^2-q^2+q*u^6+4*q*u^4+q*u^3+2*q*u^2-q*u+q-u^5+u^4+u^3-u^2

def residual (q : ℝ) :=
  q^48-q^40-q^39-q^33+q^32-3*q^31-4*q^30-4*q^29-4*q^28-4*q^27-4*q^26-
    3*q^25-2*q^24-3*q^23-4*q^22-4*q^21-4*q^20-4*q^19-4*q^18-3*q^17+
    q^16-q^15-q^9-q^8+1

theorem anti (u : ℝ) : diagD u-crossC u=(u^2-1)^2 := by
  unfold diagD crossC
  ring

theorem factor (u q : ℝ) :
    cubic u (q*unitR u) = u^2*(u-1)^4*(u+1)^5*reduced u q := by
  unfold cubic unitR diagA crossB crossC diagD reduced
  ring

theorem eliminate (q : ℝ) : reduced (q^8) q = -q*(q-1)*residual q := by
  unfold reduced residual
  ring

theorem criterion {q : ℝ} (h : 1<q) :
    (q*unitR (q^8) - (diagD (q^8)-crossC (q^8))) * cubic (q^8) (q*unitR (q^8)) = 0
    ↔ residual q = 0 := by
  have p : 0<q := zero_lt_one.trans h
  have l : 1<q^8 := one_lt_pow h (by norm_num)
  have k : 1<(q^8)^2 := one_lt_pow l (by norm_num)
  have a : 0<q*unitR (q^8) - (diagD (q^8)-crossC (q^8)) := by
    rw [anti,unitR,←mul_assoc]
    exact sub_pos.mpr (lt_mul_of_one_lt_left (sq_pos_of_pos (sub_pos.mpr k))
      (one_lt_mul_of_lt_of_le h l.le))
  have hl := sub_pos.mpr l
  rw [factor,eliminate,←mul_assoc,←mul_assoc]
  exact mul_eq_zero.trans (or_iff_right (mul_ne_zero
    (mul_ne_zero a.ne' (by positivity : (q^8)^2*(q^8-1)^4*(q^8+1)^5≠0))
    (mul_ne_zero (neg_ne_zero.mpr p.ne') (sub_ne_zero.mpr h.ne'))))

#print axioms factor
#print axioms criterion
end Words157
