import Stride174Separate

namespace Stride174
open Growth148 MovingPole148 PowerSeries Finset
open scoped BigOperators
noncomputable section
variable {a : ℕ → ℝ} {w r : ℕ}

theorem combine {x δ A B y t z : ℝ} (D r : ℕ)
    (hx : 1 ≤ x) (hd : 0 < δ) (ha : 0 < A) (hb : 0 ≤ B)
    (hy : 0 ≤ y) (ht : y ≤ t) (hz : δ*z ≤ A*x^D*y+B*x^r*t) :
    z ≤ ((A+B)/δ)*x^(D+r)*t := by
  have d1 := pow_le_pow_right hx (Nat.le_add_right D r)
  have d2 := pow_le_pow_right hx (Nat.le_add_left r D)
  have u := mul_le_mul (mul_le_mul_of_nonneg_left d1 ha.le) ht hy
    (mul_nonneg ha.le (pow_nonneg (zero_le_one.trans hx) _))
  have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d2 hb) (hy.trans ht)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff hd,mul_comm z,add_mul,add_mul]
  exact hz.trans (add_le_add u v)

theorem no_slow (h : Moment a) (g : Idx w r → ℝ) (nz : ∃ ij,g ij ≠ 0)
    {c : ℝ} (hc : 0<c) (M : ℕ) (fast : ∀ m ≥ M,c*(m:ℝ)^3 ≤ Real.log (a (2*m)))
    (A : ℝ) (ha : 0<A) (D L : ℕ)
    (slow : ∀ N ≥ L, |∑ ij,g ij*coeff ℝ (N+1) (sectionJet a w r ij)| ≤
       A*((N:ℝ)+1)^D*a (top w N)) : False := by
  obtain ⟨i,hi,δ,hd,U,u⟩ := leading_row g nz
  let B := (∑ j ∈ univ.erase i, mass g j)
  have hb : 0 ≤ B := sum_nonneg (fun j _ => mass_nn g j)
  apply too_fast a h.pos hc (div_pos (add_pos_of_pos_of_nonneg ha hb) hd)
    (D+r) M (L+U) fast
  intro N hN
  have le : N ≤ top w N+i.val := by
    unfold top
    rw [Nat.succ_mul]
    exact ((Nat.le_add_left N (w*N)).trans (Nat.le_add_right _ w)).trans
      (Nat.le_add_right _ i.val)
  apply move_bound h le
  apply combine D r (le_add_of_nonneg_left (Nat.cast_nonneg N)) hd ha hb
    (h.pos (top w N)).le (h.mono (Nat.le_add_right _ _))
  exact (mul_le_mul_of_nonneg_right (u (N+1) (by omega)) (h.pos _).le).trans
    ((peel h g i hi N).trans (add_le_add (slow N (by omega)) le_rfl))

theorem joint_free (h : Moment a) (w r : ℕ)
    {c : ℝ} (hc : 0<c) (M : ℕ)
    (fast : ∀ m ≥ M,c*(m:ℝ)^3 ≤ Real.log (a (2*m)))
    (p : Relation (Idx w r)) (hb : bounded p)
    (witness : ∃ v : Idx w r → Series,ev v p ≠ 0) :
    ev (sectionJet a w r) p ≠ 0 := by
  classical
  let f := sectionJet a w r
  intro rel
  obtain ⟨v,hv⟩ := witness
  obtain ⟨q,bq,zero,nz⟩ := Minimal148.reduce f v p hb rel hv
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
  obtain ⟨C,D,hC,rest⟩ := remainder (env_moment h w) (section_bound h w r) q bq
  let g := fun i => coeff ℝ d (grad f q i)
  have ht := (env_moment h w).pos (d+1)
  apply no_slow h g (Nat.find_spec ord) hc M fast _ (div_pos (mul_pos hC ht) (h.pos w)) D (d+1)
  intro N hN
  have key := first_pole_equation q f (fun i => tail (f i) (N+1)) (N+1) d
    (by omega) zero lo
  simp only [tail,coeff_mk,add_zero] at key
  have eq := congrArg abs (eq_neg_of_add_eq_zero_left key)
  rw [abs_neg] at eq
  have b := rest N (d+(N+1)) (by omega)
  rw [cap,min_eq_left (by omega),show d+(N+1)-N=d+1 by omega] at b
  change |∑ ij,g ij*coeff ℝ (N+1) (f ij)| ≤ _
  rw [←eq]
  exact b.trans_eq (by unfold envelope;ring)

#print axioms no_slow
#print axioms joint_free
end
end Stride174
