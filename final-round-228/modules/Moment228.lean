import Slope228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

theorem peak (n : ℕ) (x : ℝ) (a : 0≤x) (_b : x≤1) : x^n*(1+n*(1-x))≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have u : 0≤x^n*((n:ℝ)+1)*(1-x)^2 := by positivity
    linarith only [ih,u]

theorem shortSum (n : ℕ) (x : ℝ) (a : 0≤x) (b : x≤1) :
    (n+1:ℝ) ≤ (1+n*(1-x))*(∑j∈range (n+1),x^j) := by
  have h : (n:ℝ)*x^(n+1)≤∑j∈range n,x^(j+1) := by
    have h' := sum_le_sum (s:=range n) (f:=fun _=>x^(n+1)) (g:=fun j=>x^(j+1))
      (fun i hi=>pow_le_pow_of_le_one a b (Nat.succ_le_succ (mem_range.mp hi).le))
    simpa only [sum_const,nsmul_eq_mul,card_range] using h'
  have r : (n:ℝ)*x^(n+1)+1≤∑j∈range (n+1),x^j := by
    rw [sum_range_succ',pow_zero]
    exact add_le_add_right h _
  rw [add_mul,one_mul,mul_assoc,mul_neg_geom_sum]
  linarith only [r]

theorem tune (n : ℕ) (h : 0<n) :
    let u := 1/√((n:ℝ)+1)
    0<u ∧ u<1 ∧ u^2*(n+1)=1 := by
  have k : 0<(n:ℝ) := by exact_mod_cast h
  have s : 1<√((n:ℝ)+1) := by
    simpa only [sqrt_one] using sqrt_lt_sqrt (zero_le_one : (0:ℝ)≤1)
      (show (1:ℝ)<(n:ℝ)+1 by linarith)
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr s,?_⟩
  rw [div_pow,sq_sqrt (by positivity),one_pow]
  field_simp

theorem tuneDen (u x : ℝ) (n : ℕ) (e : u^2*((n:ℝ)+1)=1) :
    den (1-u^2) x=u^2*(1+n*(1-x)) := by
  unfold den
  linarith only [e,congrArg (fun t:ℝ=>t*x) e]

theorem compareWindow (n : ℕ) (x u : ℝ) (e : u^2*((n:ℝ)+1)=1)
    (h : 0<den (1-u^2) x) (hx : x∈Set.Icc 0 1) :
    1/den (1-u^2) x≤∑j∈range (n+1),x^j := by
  rw [div_le_iff h,tuneDen u x n e]
  have j := mul_le_mul_of_nonneg_left (shortSum n x hx.1 hx.2) (sq_nonneg u)
  rw [e] at j
  linarith only [j]

theorem momentBound [Nonempty I] (z : I→ℝ) (n : ℕ) (e : ∀i,z i∈Set.Ico 0 1)
    (a : AntitoneOn (potential z) (Set.Icc 0 1)) (l : 0<n) :
    0≤mom z n ∧ mom z n ≤ 1/√((n:ℝ)+1) := by
  let u := 1/√((n:ℝ)+1)
  obtain ⟨hu,lu,eq⟩ := tune n l
  have p : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨div_nonneg (sum_nonneg (fun i _=>pow_nonneg (e i).1 n)) p.le, (div_le_iff p).mpr ?_⟩
  have f (i : I) : z i^n ≤ u*(u*(1/den (1-u^2) (z i))) := by
    rw [←mul_assoc,←sq,←mul_div_assoc,mul_one,le_div_iff
      (nonneg_den _ _ (e i) (wave _ ⟨hu.le,lu.le⟩)),tuneDen u _ n eq]
    have v := mul_le_mul_of_nonneg_left (peak n _ (e i).1 (e i).2.le) (sq_nonneg u)
    linarith only [v]
  have r := sum_le_sum (s:=univ) fun i _=>f i
  simp only [←mul_sum] at r
  exact r.trans (mul_le_mul_of_nonneg_left (spinBound z u e a hu lu) hu.le)

#print axioms peak
#print axioms shortSum
#print axioms compareWindow
#print axioms momentBound

end Audit228
end
