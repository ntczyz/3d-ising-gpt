import BesselMinor105
namespace ReciprocalRank105
open Filter Matrix PhysicalScale105 FreeState105 TransferLimit104
open scoped Topology
noncomputable section
def L := 𝓝[>] (0:ℝ)
def site (x K : ℝ) := ⌊x*(Real.tanh K)⁻¹⌋₊
theorem loc (x : ℝ) (hx : 0<x) :
    Tendsto (site x) L atTop ∧ Tendsto (fun K => ((site x K:ℕ):ℝ)*Real.tanh K) L (𝓝 x) := by
  obtain ⟨_,hu,_,pos⟩ := Interval105.floor_data
  have h := tendsto_nhdsWithin_iff.mpr ⟨hu,pos⟩
  constructor
  · exact tendsto_nat_floor_atTop.comp ((tendsto_const_mul_atTop_of_pos hx).mpr (tendsto_inv_zero_atTop.comp h))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_const_nhds (x:=x)).sub hu) tendsto_const_nhds
    · filter_upwards [pos] with K hk
      have q := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x*(Real.tanh K)⁻¹)) hk
      rw [mul_assoc,inv_mul_cancel hk.ne',mul_one] at q
      unfold site; linarith
    · filter_upwards [pos] with K hk
      have q := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hx.le (inv_nonneg.mpr hk.le))) hk.le
      rwa [mul_assoc,inv_mul_cancel hk.ne',mul_one] at q

def sampleVal (x y K : ℝ) := let k := site x K+site y K
  (correlation K k/(Real.tanh K)^k)⁻¹
theorem observable (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    Tendsto (sampleVal x y) L (𝓝 (RealGram104.value (x+y))⁻¹) := by
  obtain ⟨hn,hx'⟩ := loc x hx
  obtain ⟨_,hy'⟩ := loc y hy
  obtain ⟨_,hu,_,pos⟩ := Interval105.floor_data
  let k := fun K => site x K+site y K
  have ht : Tendsto (fun K => k K+1) L atTop := tendsto_atTop_mono (f:=site x) (fun _ => by dsimp [k]; omega) hn
  have cv : Tendsto (fun K => ((k K+1:ℕ):ℝ)*Real.tanh K) L (𝓝 (x+y)) := by
    convert (hx'.add hy').add hu using 1
    · funext K; dsimp [k]; push_cast; ring
    · ring
  have p := scaling L k id (fun K => correlation K (k K)) (x+y) (x+y+1) ht hu cv
    (by filter_upwards [pos,cv.eventually (gt_mem_nhds (show x+y<x+y+1 by linarith))] with w hp h using ⟨hp,h.le⟩)
    (by filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with w h using exists_free w (le_of_lt h) _)
  exact p.inv₀ (BesselMinor105.positive _).ne'

theorem obstruction (m : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
    ¬ ∃ (T : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ),
      ∀ n,(correlation K n)⁻¹=propagate m T a b n := by
  obtain ⟨x,y,hx,hy,hd⟩ := BesselMinor105.sample (m+1)
  let H := fun K => (fun i j => sampleVal (x i) (y j) K : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
  let G : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => (RealGram104.value (x i+y j))⁻¹
  have conv : Tendsto H L (𝓝 G) := tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr
    (fun j => observable _ _ (hx i) (hy j)))
  have ev := ((continuous_id.matrix_det.tendsto G).comp conv).eventually_ne hd
  obtain ⟨ε,he,good⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.mp ev
  refine ⟨ε,he,fun K hk heK hyp => ?_⟩
  obtain ⟨T,a,b,h⟩ := hyp
  apply no_factor m (H K) (good (show K∈Set.Ioo (0:ℝ) ε from ⟨hk,heK⟩))
  obtain ⟨A,B,ab⟩ := sample_factor m ((Real.tanh K) • T) a b (fun i => site (x i) K) (fun j => site (y j) K)
  refine ⟨A,B,?_⟩
  rw [←ab]
  funext i j
  dsimp [H,sampleVal]
  rw [inv_div,div_eq_mul_inv,h]
  simp only [propagate,smul_pow,Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
theorem over_fields (m warm : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
    ∀ (F : Type*) [Field F] [Algebra ℝ F],
    ¬ ∃ (T : Matrix (Fin m) (Fin m) F) (a b : Fin m → F),
      ∀ n,algebraMap ℝ F (correlation K (warm+n))⁻¹=FieldRank105.prop m T a b n := by
  obtain ⟨x,y,hx,hy,hd⟩ := BesselMinor105.sample (m+1)
  let H (K : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => sampleVal (x i) (y j) K
  let G : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => (RealGram104.value (x i+y j))⁻¹
  have conv : Tendsto H L (𝓝 G) := tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr
    (fun j => observable _ _ (hx i) (hy j)))
  have large : ∀ᶠ K in L,∀ i,warm≤site (x i) K := Filter.eventually_all.mpr
    (fun i => (loc _ (hx i)).1.eventually (eventually_ge_atTop warm))
  have ev := ((continuous_id.matrix_det.tendsto G).comp conv).eventually_ne hd
  obtain ⟨ε,he,good⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.mp (ev.and large)
  refine ⟨ε,he,fun K hk heK F _ _ hyp => ?_⟩
  obtain ⟨det,far⟩ := good (show K∈Set.Ioo (0:ℝ) ε from ⟨hk,heK⟩)
  let f := algebraMap ℝ F
  let M := (H K).map f
  have dM : M.det≠0 := by
    rw [show M.det=f (H K).det from (f.map_det _).symm]
    exact fun h => det (f.injective (h.trans f.map_zero.symm))
  obtain ⟨T,a,b,h⟩ := hyp
  let X := fun i => site (x i) K
  let Y := fun j => site (y j) K
  let u := f (Real.tanh K)
  let A := fun i => (u^(X i)) • Matrix.vecMul a (T^(X i-warm))
  let B := fun j i => ((u^(Y i)) • (T^(Y i)).mulVec b) j
  apply FieldRank105.nonfactor dM A B
  funext i j
  have hh := h ((X i-warm)+Y j)
  have far' : warm≤X i := far i
  rw [show warm+(X i-warm+Y j)=X i+Y j by omega] at hh
  change f ((correlation K (X i+Y j)/(Real.tanh K)^(X i+Y j))⁻¹) =
    dotProduct (A i) (fun k => B k j)
  rw [inv_div,div_eq_mul_inv,_root_.map_mul,_root_.map_pow,hh]
  change u^(X i+Y j)*FieldRank105.prop m T a b (X i-warm+Y j)=dotProduct (_ • _) (_ • _)
  rw [smul_dotProduct,dotProduct_smul]
  simp only [FieldRank105.prop,pow_add,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring
end
end ReciprocalRank105
#print axioms ReciprocalRank105.obstruction

#print axioms ReciprocalRank105.over_fields
