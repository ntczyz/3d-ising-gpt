import Separate220
set_option autoImplicit false
namespace Lattice220
open Filter Finset
open scoped Topology
variable {I : Type} [Fintype I]

noncomputable def mono (x : I→ℝ) (a : I→ℕ) := ∏i,x i^(a i)
noncomputable def evalP (S : Finset (I→ℕ)) (c : (I→ℕ)→ℝ) (f : I→ℝ) :=
  ∑a∈S,c a * mono f a

theorem initMono (f g : I→ℝ) (r : ℝ) (d a : I→ℕ) (h : ∀i,f i=r^(d i)*g i) :
    mono f a=r^(cost d a)*mono g a := by
  simp only [mono,cost,h,mul_pow,←pow_mul,prod_mul_distrib,prod_pow_eq_pow_sum]

theorem monoLimit (a : I→ℕ) (f : ℕ→I→ℝ) (c : I→ℝ)
    (h : ∀i,Tendsto (fun n=>f n i) atTop (𝓝 (c i))) :
    Tendsto (fun n=>mono (f n) a) atTop (𝓝 (mono c a)) :=
  tendsto_finset_prod _ (fun i _=>(h i).pow _)

theorem monoAsymptotic (t : ℝ) (p : 0<t) (q : t<1) (d a : I→ℕ)
    (x : ℕ→I→ℝ) (c : I→ℝ) (h : ∀i,Tendsto (fun n=>x n i/(t^n)^(d i)) atTop (𝓝 (c i)))
    (m : ℕ) (j : m≤cost d a) :
    Tendsto (fun n=>mono (x n) a/(t^n)^m) atTop
      (𝓝 (if cost d a=m then mono c a else 0)) := by
  let g := fun n:ℕ=>fun i=>x n i/(t^n)^(d i)
  have e : (0:ℝ)^(cost d a-m)*mono c a=(if cost d a=m then mono c a else 0) := by
    split
    · next w => rw [w,Nat.sub_self,pow_zero,one_mul]
    · next w => rw [zero_pow (by omega),zero_mul]
  rw [←e]
  apply Tendsto.congr' _ (((tendsto_pow_atTop_nhds_zero_of_lt_one p.le q).pow
    (cost d a-m)).mul (monoLimit a g c h))
  apply eventually_atTop.mpr
  refine ⟨0,?_⟩
  intro n _
  have u : ∀i,x n i=(t^n)^(d i)*g n i :=
    fun _=>(mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ p.ne'))).symm
  change (t^n)^(cost d a-m)*mono (g n) a=mono (x n) a/(t^n)^m
  rw [initMono _ _ _ _ _ u,pow_sub₀ _ (pow_ne_zero _ p.ne') j,div_eq_mul_inv]
  exact mul_right_comm _ _ _

#print axioms initMono
#print axioms monoLimit
#print axioms monoAsymptotic
end Lattice220
