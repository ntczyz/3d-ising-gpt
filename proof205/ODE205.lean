import Peaks205

namespace Stack205
open Filter Real PowerSeries MovingPole148
open scoped Topology BigOperators
noncomputable section
variable {F : Type*} [NormedField F] [CharZero F] {c : ℝ} {n : ℕ}

theorem would_vanish {f : PowerSeries F} (h : Peaks f c)
    (p : Temp186.Relation F (Fin n)) (hb : Temp186.bounded (value F) p)
    (rel : ev (jets f n) p = 0) (d : ℕ)
    (off : ∀ i, ∀ t < d, coeff F t (grad (jets f n) p i) = 0) :
    Tendsto (fun r : ℕ => (Rim204.packed (fun i =>
      coeff F d (grad (jets f n) p i))).eval (2*(r:F))) atTop (𝓝 0) := by
  let v := fun i => coeff F d (grad (jets f n) p i)
  obtain ⟨δ,hδ,hlo⟩ := h.even
  obtain ⟨C,D,_,rest⟩ := Temp186.remainder (gaussianMoment h.positive)
    (controlled_jets h n) p hb
  have L := (quadratic_escape C h.positive D d).div_const δ
  rw [zero_div] at L
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (eventually_of_forall fun r => norm_nonneg _) ?_ L
  filter_upwards [hlo,eventually_ge_atTop (d+2)] with r hr rd
  let t := 2*r-1
  have he : t+1 = 2*r := by dsimp [t]; omega
  have eqn := first_pole_equation p (jets f n)
    (fun i => Temp186.tail (jets f n i) (t+1)) (t+1) d
    (by omega) rel off
  simp only [Temp186.tail,coeff_mk,add_zero] at eqn
  have lhs := congrArg norm (eq_neg_of_add_eq_zero_left eqn)
  rw [norm_neg] at lhs
  change ‖coeff F _ (ev (fun i => Temp186.cut (jets f n i) t) p)‖ =
    ‖∑ i, v i * coeff F (t+1) (jets f n i)‖ at lhs
  have up := rest t (d+(t+1)) (by omega)
  change ‖coeff F _ _‖ ≤ _ at up
  rw [lhs,Growth148.cap,min_eq_left (by omega),show d+(t+1)-t=d+1 by omega,he] at up
  have read : (∑ i, v i * coeff F (2*r) (jets f n i)) =
      (Rim204.packed v).eval (2*(r:F)) * coeff F (2*r) f := by
    rw [Rim204.packed_eval,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [jets,coeff_mk,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have ht : (t:ℝ)+1=2*(r:ℝ) := by exact_mod_cast he
  have ht' : (t:ℝ)=2*(r:ℝ)-1 := by linarith
  rw [read,norm_mul,ht,show scale c t = exp (c*(t:ℝ)^2) from rfl,ht'] at up
  have pos : 0 < scale c (2*r) := exp_pos _
  rw [le_div_iff hδ,le_div_iff pos,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans up

theorem no_ode {f : PowerSeries F} (h : Peaks f c)
    (p : Temp186.Relation F (Fin n)) (hb : Temp186.bounded (value F) p)
    (live : ∃ w, ev w p ≠ 0) : ev (jets f n) p ≠ 0 := by
  classical
  intro rel
  obtain ⟨w,hw⟩ := live
  obtain ⟨q,hq,zero,nz⟩ := Temp186.reduce (jets f n) w p hb rel hw
  have some_d : ∃ d, ∃ i, coeff F d (grad (jets f n) q i) ≠ 0 := by
    by_contra! kill
    obtain ⟨i,hi⟩ := nz
    apply hi
    ext d
    rw [kill d i,map_zero]
  let d := Nat.find some_d
  have lo : ∀ i, ∀ t < d, coeff F t (grad (jets f n) q i) = 0 := by
    intro i t ht
    by_contra bad
    exact Nat.find_min some_d ht ⟨i,bad⟩
  let v := fun i => coeff F d (grad (jets f n) q i)
  have ne : Rim204.packed v ≠ 0 := by
    obtain ⟨i,hi⟩ := Nat.find_spec some_d
    intro zero
    apply hi
    change v i = 0
    rw [←Rim204.packed_coeff v i,zero,Polynomial.coeff_zero]
  exact poly_escape _ ne (would_vanish h q hq zero d lo)

#print axioms would_vanish
#print axioms no_ode
end
end Stack205
