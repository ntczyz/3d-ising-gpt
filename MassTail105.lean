import RationalDistance105
import TailRec105
namespace MassTail105
open Filter BigOperators
noncomputable section

def space {r : ℕ} (c : Fin r → ℝ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {a | Tendsto a atTop (nhds 0) ∧ TailRec105.Recur a r c}
  zero_mem' := ⟨tendsto_const_nhds,by intro n; simp⟩
  add_mem' := by
    rintro f g ⟨hf,rf⟩ ⟨hg,rg⟩
    refine ⟨by simpa using hf.add hg,?_⟩
    intro n; simp [Pi.add_apply,rf n,rg n,mul_add,Finset.sum_add_distrib]
  smul_mem' := by
    rintro t f ⟨hf,rf⟩
    refine ⟨by simpa using hf.const_mul t,?_⟩
    intro n; simp only [Pi.smul_apply,smul_eq_mul,rf n,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring

def initial {r : ℕ} (c : Fin r → ℝ) : space c →ₗ[ℝ] (Fin r → ℝ) where
  toFun f i := f.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem init_inj {r : ℕ} (c : Fin r → ℝ) : Function.Injective (initial c) := by
  intro f g h
  apply Subtype.ext; funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<r
    · exact congrFun h ⟨n,hn⟩
    have e : n=n-r+r := by omega
    rw [e,f.property.2 (n-r),g.property.2 (n-r)]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih (n-r+i.val) (by have := i.isLt; omega)]

def diff {r : ℕ} (c : Fin r → ℝ) : space c →ₗ[ℝ] space c where
  toFun f := ⟨fun n => f.val (n+1)-f.val n,by
    refine ⟨by simpa using (f.property.1.comp (tendsto_add_atTop_nat 1)).sub f.property.1,?_⟩
    intro n
    dsimp only
    rw [show n+r+1=n+1+r by omega,f.property.2 (n+1),f.property.2 n]
    simp only [mul_sub,Finset.sum_sub_distrib]
    apply congrArg (fun t => t-_)
    apply Finset.sum_congr rfl
    intro i _; rw [show n+1+i.val=n+i.val+1 by omega]⟩
  map_add' f g := by apply Subtype.ext; funext n; change f.val (n+1)+g.val (n+1)-(f.val n+g.val n)=(f.val (n+1)-f.val n)+(g.val (n+1)-g.val n); ring
  map_smul' t f := by apply Subtype.ext; funext n; change t*f.val (n+1)-t*f.val n=t*(f.val (n+1)-f.val n); ring

theorem diff_inj {r : ℕ} (c : Fin r → ℝ) : Function.Injective (diff c) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have step (n : ℕ) : f.val (n+1)=f.val n := sub_eq_zero.mp (congrFun (congrArg Subtype.val hf) n)
  have same (n : ℕ) : f.val n=f.val 0 := by induction n with | zero => rfl | succ n ih => exact (step n).trans ih
  have cv : Tendsto f.val atTop (nhds (f.val 0)) := tendsto_const_nhds.congr (fun n => (same n).symm)
  have z := tendsto_nhds_unique cv f.property.1
  exact Subtype.ext (funext (fun n => (same n).trans z))

theorem converges {r : ℕ} (c : Fin r → ℝ) (a : ℕ → ℝ) (cv : Tendsto a atTop (nhds 0))
    (rec : TailRec105.Recur a r c) : ∃ L : ℝ,Tendsto (fun n => ∑ i∈Finset.range n,a i) atTop (nhds L) := by
  letI : FiniteDimensional ℝ (space c) := FiniteDimensional.of_injective (initial c) (init_inj c)
  have onto := LinearMap.injective_iff_surjective.mp (diff_inj c)
  obtain ⟨g,hg⟩ := onto (⟨a,cv,rec⟩ : space c)
  have s (n : ℕ) : g.val (n+1)-g.val n=a n := congrFun (congrArg Subtype.val hg) n
  refine ⟨-g.val 0,?_⟩
  simp_rw [←s,Finset.sum_range_sub]
  simpa using g.property.1.sub_const (g.val 0)

theorem dyadic (a : ℕ → ℝ) (A : ℝ) (pos : 0<A)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*a n) atTop (nhds A)) :
    ¬ ∃ L : ℝ,Tendsto (fun n => ∑ i∈Finset.range n,a i) atTop (nhds L) := by
  rintro ⟨L,cv⟩
  have dbl : Tendsto (fun n : ℕ => n+n) atTop atTop := tendsto_atTop_mono (f:=id) (fun _ => by dsimp; omega) tendsto_id
  have zero := (cv.comp dbl).sub cv
  have small := zero.eventually (gt_mem_nhds (show L-L<A/4 by linarith))
  obtain ⟨M,hm⟩ := eventually_atTop.mp (amp.eventually (lt_mem_nhds (show A/2<A by linarith)))
  obtain ⟨N,hn⟩ := eventually_atTop.mp small
  let n := max M N+1
  have pn : 0<n := by dsimp [n]; omega
  have pr : (0:ℝ)<n := by exact_mod_cast pn
  have bound (i : ℕ) (hi : i∈Finset.range n) : (A/4)/(n:ℝ)≤a (n+i) := by
    have hh := hm (n+i) (by dsimp [n]; omega)
    change A/2<((n+i:ℕ):ℝ)*a (n+i) at hh
    rw [Nat.cast_add] at hh
    have pi : (i:ℝ)<n := by exact_mod_cast Finset.mem_range.mp hi
    have ha : 0<a (n+i) := pos_of_mul_pos_right (show 0<((n:ℝ)+i)*a (n+i) by linarith) (by positivity)
    apply (div_le_iff pr).2
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr pi.le) ha.le]
  have block := Finset.sum_le_sum bound
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at block
  have ct : (n:ℝ)*((A/4)/(n:ℝ))=A/4 := by field_simp; ring
  rw [ct] at block
  have last := hn n (by dsimp [n]; omega)
  change (∑ i∈Finset.range (n+n),a i)-(∑ i∈Finset.range n,a i)<A/4 at last
  rw [Finset.sum_range_add] at last
  linarith

theorem fixed_temperature (C : ℕ → ℝ) (ρ A : ℝ) (hA : 0<A)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*(ρ^n*C n)) atTop (nhds A)) :
    ∀ r,¬∃ (B : ℕ) (c : Fin r → ℝ),∀ n,B≤n → C (n+r)=∑ i,c i*C (n+i.val) := by
  let f := fun n => ρ^n*C n
  have cv : Tendsto f atTop (nhds 0) := by
    have h := amp.mul tendsto_inverse_atTop_nhds_zero_nat
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change ((n:ℝ)*f n)*(n:ℝ)⁻¹=f n
    have ne : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    field_simp
  rintro r ⟨B,c,rec⟩
  let t := fun i : Fin r => ρ^(r-i.val)*c i
  have tail (n : ℕ) (hn : B≤n) : f (n+r)=∑ i,t i*f (n+i.val) := by
    dsimp only [f,t]
    rw [rec n hn,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show n+r=(r-i.val)+(n+i.val) by have := i.isLt; omega,pow_add]
    ring
  obtain ⟨v,h⟩ := TailRec105.delay f B r t tail
  exact dyadic f A hA amp (converges v f cv h)

theorem no_fraction (C : ℕ → ℝ) (ρ A : ℝ) (hA : 0<A)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*(ρ^n*C n)) atTop (nhds A))
    (F : Type*) [Field F] [Algebra ℝ F] :
    ¬ ∃ P Q : Polynomial F,Q.coeff 0≠0 ∧ ∀ n,
      RationalDistance105.coefficient Q (fun i => algebraMap ℝ F (C i)) n=P.coeff n := by
  rintro ⟨P,Q,hq,h⟩
  obtain ⟨c,rec⟩ := RationalDistance105.recurrence P Q _ Q.natDegree le_rfl hq h
  let m := Algebra.linearMap ℝ F
  obtain ⟨L,hl⟩ := m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (algebraMap ℝ F).injective)
  have sec (x : ℝ) : L (algebraMap ℝ F x)=x := LinearMap.congr_fun hl x
  have prod (x : ℝ) (y : F) : L (y*algebraMap ℝ F x)=L y*x := by
    rw [mul_comm,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  apply fixed_temperature C ρ A hA amp Q.natDegree
  exact ⟨P.natDegree+1,fun i => L (c i),fun n hn => by
    simpa only [sec,map_sum,prod] using congrArg L (rec n hn)⟩

end
end MassTail105
#print axioms MassTail105.no_fraction





