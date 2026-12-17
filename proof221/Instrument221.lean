import Finite221
set_option autoImplicit false
namespace Interval221

def bitSeed (q h p x : ℝ) := x=P (exchange q h) p ∨ x=P (exchange q 0) p

theorem fixedSeed (q h p : ℝ) (u : 0<q) (v : q<1) (a : 0<h) (b : h<1) (s : 0≤p)
    (t : p<1) : loose (bitSeed q h p) 1 := by
  obtain ⟨w,y,z⟩ := positive _ _ u v a b
  exact first (P_pos _ _ w.le s) (P_strict _ _ _ w.le y z.le s t)
    (P_one _ _ (le_trans w.le y.le) z s t).le (Or.inl rfl) (Or.inr rfl)

-- The inequalities used in Corner156Sum for the physical coupling.
theorem realTemperature (K : ℝ) (h : 0<K) : 0 < Real.tanh K ∧ Real.tanh K<1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor
  · apply div_pos _ (Real.cosh_pos K)
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
  · rw [div_lt_iff (Real.cosh_pos K),one_mul,Real.sinh_eq,Real.cosh_eq]
    linarith only [Real.exp_pos (-K)]

theorem powersSmall (t : ℝ) (v : 0<t) (p : t<1) (e : ℝ) (h : 0<e) :
    ∃n:ℕ,∀j≥n,0<t^j∧t^j≤e := by
  obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one h p
  exact ⟨n,fun _ j=>⟨pow_pos v _,le_trans (pow_le_pow_of_le_one v.le p.le j) k.le⟩⟩

theorem instrument (K : ℝ) (p : 0<K) (d m ℓ : ℕ)
    (a : 0<d) (b : 0<m) (w : Real.tanh K^(2*ℓ)≤1/2) :
    ∃N:ℕ,∀h:List ℝ,N≤h.length → (∀r∈h,0<r∧r≤1/10) →
    ∀ (r z : ℝ), (0 < r) → (r ≤ 1/5) → (0 ≤ z) → (z ≤ 1/5) →
    rangeData (addRoot (grown (bitSeed (Real.tanh K^(2*d))
            ((Real.tanh (2*K))^2) (Real.tanh K^m)) h) r z) (Real.tanh K^(2*ℓ)) := by
  obtain ⟨l,u⟩ := realTemperature K p
  obtain ⟨g,v⟩ := realTemperature (2*K) (by positivity)
  apply chooseAll _ _ (pow_pos l _) w
  exact fixedSeed _ _ _ (pow_pos l (2*d))
    (pow_lt_one l.le u (by omega : 2*d≠0)) (pow_pos g 2)
    (pow_lt_one g.le v (by decide : (2:ℕ)≠0)) (pow_pos l m).le (pow_lt_one l.le u b.ne')

#print axioms fixedSeed
#print axioms realTemperature
#print axioms powersSmall
#print axioms instrument
end Interval221
