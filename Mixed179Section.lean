import Mixed179Gap
namespace Stride174
open Growth148 MovingPole148 PowerSeries Finset
open scoped BigOperators
noncomputable section
variable {a : ℕ → ℝ}
-- Round 174 with additional coefficients satisfying all shifted bounds.
theorem mixed_free (h : Moment a) (w r : ℕ)
    {c : ℝ} (hc : 0<c) (M : ℕ)
    (fast : ∀ m ≥ M,c*(m:ℝ)^3 ≤ Real.log (a (2*m)))
    (p : Relation (Idx w r)) (hb : Speed178.allowed (envelope a w) p)
    (witness : ∃ v : Idx w r → Series,ev v p ≠ 0) :
    ev (sectionJet a w r) p ≠ 0 := by
  classical
  let f := sectionJet a w r
  intro rel
  obtain ⟨v,hv⟩ := witness
  obtain ⟨q,bq,zero,nz⟩ := Speed178.reduce_slow (env_moment h w) f v p hb rel hv
  have ord : ∃ d, ∃ i, coeff ℝ d (grad f q i) ≠ 0 := by
    by_contra! bad
    obtain ⟨i,hi⟩ := nz
    apply hi
    ext d
    rw [bad d i,map_zero]
  let d := Nat.find ord
  have lo : ∀ i, ∀ m < d, coeff ℝ m (grad f q i) = 0 := by
    intro i m hm
    by_contra nn
    exact Nat.find_min ord hm ⟨i,nn⟩
  obtain ⟨C,D,hC,rest⟩ := Speed178.remainder_narrow (env_moment h w) (section_bound h w r) q bq (d+1)
  let g := fun i => coeff ℝ d (grad f q i)
  have ht := (env_moment h w).pos (d+1)
  apply no_slow h g (Nat.find_spec ord) hc M fast _ (div_pos (mul_pos hC ht) (h.pos w)) D (d+1)
  intro N hN
  have key := first_pole_equation q f (fun i => tail (f i) (N+1)) (N+1) d
    (by omega) zero lo
  simp only [tail,coeff_mk,add_zero] at key
  have eq := congrArg abs (eq_neg_of_add_eq_zero_left key)
  rw [abs_neg] at eq
  have b := rest N (d+(N+1)) (by omega) (by omega)
  rw [cap,min_eq_left (by omega),show d+(N+1)-N=d+1 by omega] at b
  change |∑ ij,g ij*coeff ℝ (N+1) (f ij)| ≤ _
  rw [←eq]
  exact b.trans_eq (by unfold envelope;ring)


#print axioms mixed_free
end
end Stride174
