import Fugacity228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

theorem gasPos (k e : S→ℕ) (y : ℝ) (h : 0≤y) (unit : ∃s,k s=0 ∧ e s=0)
    (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : 0<gas k e y t := by
  obtain ⟨i,a,b⟩ := unit
  apply sum_pos' (fun j _=>mul_nonneg (pow_nonneg ht.1 (k j)) (pow_nonneg h (e j)))
  exact ⟨i,mem_univ _,by simp [a,b]⟩

theorem wave (u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) : 1-u^2∈Set.Icc (0:ℝ) 1 :=
  ⟨by nlinarith only [hu.1,hu.2],by linarith only [sq_nonneg u]⟩

theorem antiDeriv (f : ℝ→ℝ) (d u : ℝ) (h : AntitoneOn f (Set.Icc 0 1))
    (a : 0<u) (b : u<1) (r : HasDerivAt f d u) : d≤0 := by
  apply le_of_tendsto r.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsWithin_Ioi (show (0:ℝ)∈Set.Ico 0 (1-u) from
    ⟨le_rfl,sub_pos.mpr b⟩)] with t ht
  have p : f (u+t)≤f u := h ⟨a.le,b.le⟩ ⟨add_nonneg a.le ht.1.le,by linarith only [ht.2]⟩
    (le_add_of_nonneg_right ht.1.le)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr p)

theorem potDeriv (z : I→ℝ) (ez : ∀i,z i∈Set.Ico 0 1) (u : ℝ) (hu : u∈Set.Icc 0 1) :
    HasDerivAt (potential z)
      ((∑i,2*u*z i/den (1-u^2) (z i))-2*Fintype.card I/(1+u)) u := by
  have g := hasDerivAt_id' u
  have h : HasDerivAt (fun x=>∑i,log (den (1-x^2) (z i)))
      (∑i,2*u*z i/den (1-u^2) (z i)) u := by
    apply HasDerivAt.sum
    intro i _
    have v : HasDerivAt (fun x=>den (1-x^2) (z i)) (2*u*z i) u := by
      convert ((((g.pow 2).const_sub 1).mul_const (z i)).const_sub 1) using 1
      norm_num
    exact v.log (nonneg_den _ _ (ez i) (wave u hu)).ne'
  have v : 0<1+u := by linarith only [hu.1]
  have t := ((g.const_add 1).log v.ne').const_mul (2*(Fintype.card I:ℝ))
  simpa only [←mul_div_assoc,mul_one,potential] using h.sub t

theorem kernel (u x : ℝ) (p : 0<den (1-u^2) x) :
    (1-u^2)*(2*u*x/den (1-u^2) x) = 2*u*(1/den (1-u^2) x-1) := by
  field_simp [p.ne']
  unfold den
  ring

theorem spinBound (z : I→ℝ) (u : ℝ) (e : ∀i,z i∈Set.Ico 0 1)
    (g : AntitoneOn (potential z) (Set.Icc 0 1)) (a : 0<u) (b : u<1) :
    u*(∑i,1/den (1-u^2) (z i)) ≤ (Fintype.card I:ℝ) := by
  have h := antiDeriv _ _ _ g a b (potDeriv z e u ⟨a.le,b.le⟩)
  have w := wave u ⟨a.le,b.le⟩
  have v := mul_le_mul_of_nonneg_left (sub_nonpos.mp h) w.1
  have r (i : I) := kernel u _ (nonneg_den _ _ (e i) w)
  have s : (1-u^2)*(2*(Fintype.card I:ℝ)/(1+u))=2*(Fintype.card I:ℝ)*(1-u) := by
    field_simp [show 1+u≠0 by linarith only [a]]
    ring
  rw [s,mul_sum] at v
  simp only [r,←mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at v
  linarith only [v]

#print axioms gasPos
#print axioms potDeriv
#print axioms spinBound

end Audit228
end
