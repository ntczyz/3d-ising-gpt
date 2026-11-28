import RealGram104
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace TransferLimit104
open Filter BigOperators Matrix
noncomputable section

def kernel (m : ℕ) (x : ℕ → ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun i j => RealGram104.value (x i+x j)

theorem det_kernel (m : ℕ) (x : ℕ → ℝ) (pos : ∀ i,0<x i) (inc : StrictMono x) :
    (kernel m x).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  rw [←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra ne
  let w := u-v
  have hn : w≠0 := sub_ne_zero.mpr ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let c (i : ℕ) := if hi : i<m+1 then w ⟨i,hi⟩ else 0
  have ci (i : Fin (m+1)) : c i=w i := by simp [c,i.isLt]
  have exists' : ∃ i≤m,c i≠0 := ⟨j.val,Nat.le_of_lt_succ j.isLt,by simpa only [ci] using hj⟩
  have h := RealGram104.positive_definite m x pos inc c exists'
  rw [←Fin.sum_univ_eq_sum_range] at h
  simp_rw [←Fin.sum_univ_eq_sum_range] at h
  have hw : (kernel m x).mulVec w=0 := by rw [Matrix.mulVec_sub,huv,sub_self]
  have outer (i : Fin (m+1)) :
      ∑ j : Fin (m+1),c i*c j*RealGram104.value (x i+x j)=0 := by
    have row := congrFun hw i
    change ∑ j : Fin (m+1),RealGram104.value (x i+x j)*w j=0 at row
    calc
      _ = c i * (∑ j : Fin (m+1),RealGram104.value (x i+x j)*w j) := by
        simp only [Finset.mul_sum,ci]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [row,mul_zero]
  simp only [outer,Finset.sum_const_zero,lt_self_iff_false] at h

theorem eventual_det {A : Type*} (l : Filter A) (m : ℕ) (x : ℕ → ℝ)
    (pos : ∀ i,0<x i) (inc : StrictMono x)
    (H : A → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (h : ∀ i j,Tendsto (fun z => H z i j) l (nhds (kernel m x i j))) :
    ∀ᶠ z in l, (H z).det ≠ 0 := by
  have conv : Tendsto H l (nhds (kernel m x)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (h i))
  have dc := (continuous_id.matrix_det.tendsto (kernel m x)).comp conv
  exact dc.eventually_ne (det_kernel m x pos inc)

theorem no_factor (m : ℕ) (H : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (det : H.det≠0) :
    ¬∃ (L : Matrix (Fin (m+1)) (Fin m) ℝ) (R : Matrix (Fin m) (Fin (m+1)) ℝ), H=L*R := by
  rintro ⟨L,R,rfl⟩
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  have injective := Matrix.mulVec_injective_iff_isUnit.mpr unit
  have ri : Function.Injective R.mulVecLin := by
    intro u v huv
    apply injective
    simpa only [←Matrix.mulVec_mulVec] using congrArg L.mulVec huv
  have bad := LinearMap.finrank_le_finrank_of_injective ri
  simp at bad

def propagate (m : ℕ) (T : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ) (k : ℕ) :=
  dotProduct a ((T^k).mulVec b)

theorem sample_factor (m : ℕ) (T : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ)
    (p q : Fin (m+1) → ℕ) :
    ∃ (L : Matrix (Fin (m+1)) (Fin m) ℝ) (R : Matrix (Fin m) (Fin (m+1)) ℝ),
      (fun i j => propagate m T a b (p i+q j))=L*R := by
  refine ⟨fun i => Matrix.vecMul a (T^(p i)),fun k j => ((T^(q j)).mulVec b) k,?_⟩
  funext i j
  change dotProduct a ((T^(p i+q j)).mulVec b)=
    dotProduct (Matrix.vecMul a (T^(p i))) ((T^(q j)).mulVec b)
  rw [pow_add,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]

theorem absorb_scalar (m : ℕ) (T : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ)
    (u : ℝ) (k : ℕ) :
    propagate m T a b k/u^k=propagate m (u⁻¹ • T) a b k := by
  simp only [propagate,smul_pow,Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul,
    inv_pow,div_eq_mul_inv,mul_comm]

/-- All temperature-dependent hidden parameters may vary arbitrarily. -/
theorem exclude {A : Type*} (l : Filter A) (m : ℕ) (u : A → ℝ)
    (C : A → ℕ → ℝ) (d : A → ℕ) (x : ℕ → ℝ)
    (pos : ∀ i,0<x i) (inc : StrictMono x)
    (sample : ∀ i j : Fin (m+1), let k := fun z => d z*(i.val+1)+d z*(j.val+1)
      Tendsto (fun z => C z (k z)/(u z)^(k z)) l (nhds (kernel m x i j))) :
    ∀ᶠ z in l, ¬∃ (T : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ),
      ∀ k, C z k=propagate m T a b k := by
  let p (z : A) (i : Fin (m+1)) := d z*(i.val+1)
  let H (z : A) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
    fun i j => C z (p z i+p z j)/(u z)^(p z i+p z j)
  filter_upwards [eventual_det l m x pos inc H sample] with z h
  rintro ⟨T,a,b,rep⟩
  apply no_factor m (H z) h
  have F := sample_factor m ((u z)⁻¹ • T) a b (p z) (p z)
  simpa only [H,rep,absorb_scalar] using F

end
end TransferLimit104

