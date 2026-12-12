import Prefix151
open Finset Mirror150 Tile148 Return150 Restart151 Perron150
open scoped Matrix BigOperators
noncomputable section
namespace PrefixRoot152
variable {J : Type*} [Fintype J] [DecidableEq J]

def maximizing (A : Sq J) (o : J) := Classical.choose (attained A o)
def topValue (A : Sq J) (o : J) := quad A (maximizing A o)
theorem max_mem (A : Sq J) (o : J) : maximizing A o ∈ feasible J :=
  (Classical.choose_spec (attained A o)).1
theorem max_le (A : Sq J) (o : J) (v : J → ℝ) (hv : v ∈ feasible J) :
    quad A v ≤ topValue A o := (Classical.choose_spec (attained A o)).2 v hv

theorem diag_le (A : Sq J) (o : J) : A o o ≤ topValue A o := by
  have e := max_le A o _ (point_in o)
  simpa [quad,bil,point,ite_mul,mul_ite] using e

def dev (A B : Sq J) := ∑ i, ∑ j, |A i j - B i j|
theorem gap (A B : Sq J) (o : J) : topValue A o - topValue B o ≤ dev A B := by
  have h := max_mem A o
  let v := maximizing A o
  have lo : ∀ i, 0≤v i := h.1.1
  have hi : ∀ i, v i≤1 := h.1.2
  refine (sub_le_sub_left (max_le B o v h) (topValue A o)).trans ?_
  change quad A v - quad B v ≤ _
  simp only [quad,bil,←sum_sub_distrib,dev,←sub_mul,←mul_sub]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  calc
    _ ≤ 1 * |A i j-B i j| * 1 := by
      exact mul_le_mul
        ((mul_le_mul_of_nonneg_left (le_abs_self _) (lo i)).trans
          (mul_le_mul_of_nonneg_right (hi i) (abs_nonneg _))) (hi j) (lo j) (by positivity)
    _ = _ := by ring

theorem top_flow {A : ℝ → Sq J} (h : Flow A) (o : J) :
    Continuous (fun z => topValue (A z) o) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hg : Continuous (fun z => dev (A z) (A x)) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((h i j).sub continuous_const).abs
  refine Metric.continuousAt_iff.mpr fun ε e => ?_
  obtain ⟨δ,hδ,w⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x:=x)) ε e
  refine ⟨δ,hδ,fun {y} hy => ?_⟩
  have b := w hy
  have f : dev (A x) (A x)=0 := by simp [dev]
  rw [Real.dist_eq,f,sub_zero] at b
  rw [Real.dist_eq,abs_lt]
  have b' := lt_of_le_of_lt (le_abs_self _) b
  have e' : dev (A x) (A y)=dev (A y) (A x) := by
    unfold dev
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => abs_sub_comm _ _
  exact ⟨by linarith [gap (A x) (A y) o], (gap _ _ _).trans_lt b'⟩

theorem top_eigen (A : Sq J) (o : J) (ha : Aᵀ=A)
    (hp : ∀ i j, 0<A i j) (one : topValue A o=1) :
    ∃ v, (∀ i, 0<v i) ∧ A *ᵥ v=v := by
  have eq (i j : J) : A i j=A j i := congrArg (fun B : Sq J => B j i) ha
  let v := maximizing A o
  have h := max_mem A o
  have k : A *ᵥ v=v := by
    funext i
    have e := Perron150.eigen eq hp h (max_le A o) i
    rw [show quad A (maximizing A o)=1 from one,one_mul] at e
    exact e
  have nn : ∀ i, 0≤v i := h.1.1
  have nz : ∃ j, 0<v j := by
    by_contra! f
    have z : len v=0 := sum_eq_zero fun i _ =>
      show v i * v i=0 by rw [le_antisymm (f i) (nn i),mul_zero]
    exact zero_ne_one (z.symm.trans h.2)
  obtain ⟨j,hj⟩ := nz
  refine ⟨v,fun i => ?_,k⟩
  rw [←k]
  exact sum_pos' (fun r _ => mul_nonneg (hp _ _).le (nn _))
    ⟨j,mem_univ _,mul_pos (hp _ _) hj⟩

#print axioms gap
#print axioms top_flow
#print axioms top_eigen
end PrefixRoot152
