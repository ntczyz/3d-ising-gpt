import Mixed179Gap
namespace Mixed179
open Speed178 Real
noncomputable section

theorem log_gap {x y : ℝ} (p : 0<x) (h : x≤1/4) (a : L x ≤ y) (b : y ≤ U x) :
    0 ≤ log x-log y ∧ log x-log y ≤ 16*x^2 := by
  have k := (half p h).trans a
  have q : 0<y := by linarith
  have lo := (lower p).trans a
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log q (b.trans (upper p h)))
  · rw [← Real.log_div p.ne' q.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos p q)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff q]
    linarith only [lo,mul_le_mul_of_nonneg_left k (sq_nonneg x)]

theorem inverse_bound {t z Wt Wz : ℝ} {N : ℕ} (hn : 0<N)
    (pt : 0<t) (ht : t≤1/4) (pz : 0<z) (hz : z≤1/4)
    (at0 : L t ≤ Wt) (bt : Wt ≤ U t)
    (az : L z ≤ Wz) (bz : Wz ≤ U z)
    (relation : Wz = Wt^N) (big : 3≤N) :
    0 ≤ log z/(N:ℝ)-log Wt ∧
    log z/(N:ℝ)-log Wt ≤ 16*(t^N)^2/(N:ℝ) := by
  have pp : 0 < (N:ℝ) := by exact_mod_cast hn
  have ov : overlap t z N := by
    constructor
    · exact az.trans (relation.le.trans
        (pow_le_pow_left ((div_pos pt (by norm_num : (0:ℝ)<2)).le.trans
        ((half pt ht).trans at0)) bt _))
    · exact (pow_le_pow_left ((div_pos pt (by norm_num : (0:ℝ)<2)).le.trans
        (half pt ht)) at0 N).trans (relation.ge.trans bz)
  have bound := (window pt ht pz hz big ov).2
  obtain ⟨nn,ub⟩ := log_gap pz hz az bz
  rw [relation, Real.log_pow] at nn ub
  rw [show log z/(N:ℝ)-log Wt=(log z-(N:ℝ)*log Wt)/(N:ℝ) by field_simp]
  exact ⟨div_nonneg nn pp.le,div_le_div_of_nonneg_right
    (ub.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left pz.le bound.le 2) (by norm_num))) pp.le⟩

theorem iterate {W h : ℝ → ℝ} {b : ℕ} (rule : ∀ x, 0<x → x≤1/4 →
    0<h x ∧ h x≤1/4 ∧ W (h x)=(W x)^b)
    {t : ℝ} (p : 0<t) (q : t≤1/4) (n : ℕ) :
    0<h^[n] t ∧ h^[n] t≤1/4 ∧ W (h^[n] t)=W t^(b^n) := by
  induction n with
  | zero => simpa using And.intro p q
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a,c,e⟩ := rule _ ih.1 ih.2.1
    exact ⟨a,c,by rw [e,ih.2.2,← pow_mul,pow_succ b]⟩

#print axioms log_gap
#print axioms inverse_bound
#print axioms iterate
end
end Mixed179
