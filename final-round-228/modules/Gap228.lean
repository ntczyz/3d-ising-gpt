import Moment228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

def term (m : ℕ→ℝ) (w : ℝ) (k : ℕ) := m (k+1)*w^(k+1)/(2*((k:ℝ)+1))
def bounded (m : ℕ→ℝ) := ∀n : ℕ,0<n → 0≤m n ∧ m n≤1/√((n:ℝ)+1)

theorem termPos (m : ℕ→ℝ) (w : ℝ) (b : bounded m) (a : 0≤w) (k : ℕ) :
    0≤term m w k :=
  div_nonneg (mul_nonneg (b _ (Nat.succ_pos k)).1 (pow_nonneg a _)) (by positivity)

theorem gap (k : ℕ) (h : 0<k) :
    1/(2*((k:ℝ)+1)*√((k:ℝ)+2))≤1/√(k:ℝ)-1/√((k:ℝ)+1) := by
  have p : (0:ℝ)<k := by exact_mod_cast h
  let a := √(k:ℝ)
  let b := √((k:ℝ)+1)
  have ha : 0<a := sqrt_pos.mpr p
  have hb : 0<b := sqrt_pos.mpr (by positivity)
  have e : a^2=(k:ℝ) := sq_sqrt p.le
  have f : b^2=(k:ℝ)+1 := sq_sqrt (by positivity)
  have t : b≤√((k:ℝ)+2) := sqrt_le_sqrt (by linarith only)
  have v : 0≤(b-a)^2*(2*b+a) := by positivity
  have w : a≤2*((k:ℝ)+1)*(b-a) := by
    apply sub_nonneg.mp
    have c : b^2-a^2=1 := by rw [f,e]; ring
    rw [←f]
    calc
      _ = (b-a)^2*(2*b+a)+(b^2-a^2-1)*a := by ring
      _ ≥ 0 := by rw [c,sub_self,zero_mul,add_zero]; exact v
  calc
    _ ≤ 1/(2*((k:ℝ)+1)*b) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left t (by positivity))
    _ ≤ 1/a-1/b := by
      rw [div_sub_div _ _ ha.ne' hb.ne',div_le_div_iff (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right w hb.le]

theorem stepTerm (m : ℕ→ℝ) (w : ℝ) (b : bounded m) (a : w∈Set.Icc 0 1)
    (N k : ℕ) (l : 0<N) (h : N≤k) :
    term m w k ≤ w^(N+1)/√(k:ℝ)-w^(N+1)/√((k:ℝ)+1) := by
  have v := (b _ (Nat.succ_pos k)).2
  rw [Nat.cast_succ,add_assoc,one_add_one_eq_two] at v
  have q := mul_le_mul v (pow_le_pow_of_le_one a.1 a.2 (Nat.succ_le_succ h))
    (pow_nonneg a.1 _) (by positivity)
  have t := div_le_div_of_nonneg_right q (show 0≤2*((k:ℝ)+1) by positivity)
  have g := mul_le_mul_of_nonneg_left (gap k (l.trans_le h)) (pow_nonneg a.1 (N+1))
  refine t.trans ?_
  simp only [mul_sub,←mul_div_assoc,mul_one] at g
  rw [div_mul_eq_mul_div,one_mul,div_div]
  simpa only [mul_comm] using g

#print axioms gap
#print axioms stepTerm

end Audit228
end
