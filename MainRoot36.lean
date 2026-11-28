import Bands34
namespace MainRoot36
open scoped BigOperators
theorem self_loop {ι : Type*} [Fintype ι] (o : ι) (M : ι → ι → ℝ) (v : ι → ℝ) (r : ℝ)
    (loop : M o o=1) (nonneg : ∀ i, 0≤M o i*v i) (pos : 0<v o)
    (eigen : ∑ i, M o i*v i=r*v o) : 1≤r := by
  classical
  have h : M o o*v o ≤ ∑ i, M o i*v i :=
    Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ o)
  rw [loop,one_mul,eigen] at h
  nlinarith
theorem power_bound (q : ℝ) (hq : 0≤q) (h : q≤1) (n : ℕ) : q^n≤1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; calc
      q^n*q ≤ 1*q := mul_le_mul_of_nonneg_right ih hq
      _ ≤ 1 := by simpa using h
theorem relative (q r : ℝ) (a h : ℕ) (hq : 0<q) (o : q<1) (pr : 1≤r) :
    ((1-q^2)^a*q^h)/r ≤ (1-q^2)^a := by
  rw [div_le_iff (by linarith : 0<r)]
  apply mul_le_mul_of_nonneg_left (le_trans (power_bound q hq.le o.le h) pr)
  apply pow_nonneg
  nlinarith [mul_pos (sub_pos.mpr o) (by linarith : 0<1+q)]
end MainRoot36
