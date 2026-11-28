import ReciprocalRank105
namespace GenericTemp105
open Filter Matrix FreeState105 ReciprocalRank105
open scoped Topology
noncomputable section
def zeros (I : Set ℝ) (f : ℝ → ℝ) := {x | x∈I ∧ f x=0}

theorem countable_zeros (I : Set ℝ) (conn : IsPreconnected I) (f : ℝ → ℝ)
    (af : AnalyticOn ℝ f I) (somewhere : ∃ t∈I,f t≠0) : (zeros I f).Countable := by
  obtain ⟨t,ht,hn⟩ := somewhere
  let S := zeros I f
  have disc : DiscreteTopology S := by
    apply discreteTopology_subtype_iff.mpr
    intro x hx
    rcases (af x hx.1).eventually_eq_zero_or_eventually_ne_zero with bad|good
    · exact False.elim (hn ((af.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0)
        (fun _ _ => analyticAt_const) conn hx.1 bad) ht))
    · apply Filter.empty_mem_iff_bot.mp
      have sep : Sᶜ∈𝓝[≠] x := good.mono (fun y hy h => hy h.2)
      exact mem_inf_iff.mpr ⟨Sᶜ,sep,S,Filter.mem_principal_self _,by simp⟩
  haveI := disc
  haveI : Countable S := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  exact Set.to_countable S

def minor {m : ℕ} (a : ℝ → ℕ → ℝ) (X Y : Fin m → ℕ) (K : ℝ) : ℝ :=
  Matrix.det fun i j => a K (X i+Y j)
theorem analytic_minor {m : ℕ} (a : ℝ → ℕ → ℝ) (I : Set ℝ)
    (h : ∀ n,AnalyticOn ℝ (fun t => a t n) I) (X Y : Fin m → ℕ) : AnalyticOn ℝ (minor a X Y) I := by
  intro z hz
  unfold minor
  simp only [Matrix.det_apply]
  apply Finset.analyticAt_sum
  intro p _
  simp only [Units.smul_def,zsmul_eq_mul]
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_prod
  intro i _
  exact h _ z hz

def R (K : ℝ) (n : ℕ) := (correlation K n)⁻¹
theorem freeze (r : ℝ) (hr : 0<r) (m warm : ℕ) :
    ∃ X Y : Fin (m+1) → ℕ,(∀ i,warm≤X i) ∧ ∃ t∈Set.Ioo (0:ℝ) r,minor R X Y t≠0 := by
  obtain ⟨x,y,hx,hy,hd⟩ := BesselMinor105.sample (m+1)
  let H (K : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => sampleVal (x i) (y j) K
  let G : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => (RealGram104.value (x i+y j))⁻¹
  have cv : Tendsto H L (𝓝 G) := tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr
    (fun j => observable _ _ (hx i) (hy j)))
  have large : ∀ᶠ K in L,∀ i,warm≤site (x i) K := Filter.eventually_all.mpr
    (fun i => (loc _ (hx i)).1.eventually (eventually_ge_atTop warm))
  have ev := ((continuous_id.matrix_det.tendsto G).comp cv).eventually_ne hd
  obtain ⟨ε,he,good⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.mp (ev.and large)
  let t := min r ε/2
  have p : 0<t := div_pos (lt_min hr he) (by norm_num)
  have p' : t<min r ε := by dsimp [t]; linarith [lt_min hr he]
  obtain ⟨hn,far⟩ := good (show t∈Set.Ioo (0:ℝ) ε from ⟨p,p'.trans_le (min_le_right _ _)⟩)
  let X := fun i => site (x i) t
  let Y := fun i => site (y i) t
  let M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => R t (X i+Y j)
  let u := Real.tanh t
  refine ⟨X,Y,far,t,⟨p,p'.trans_le (min_le_left _ _)⟩,fun h => hn ?_⟩
  have mat : H t=diagonal (fun i => u^(X i))*M*diagonal (fun i => u^(Y i)) := by
    ext i j; rw [mul_diagonal,diagonal_mul]
    dsimp [H,sampleVal,M,R,X,Y,u]
    rw [inv_div,div_eq_mul_inv,pow_add]; ring
  change (H t).det=0
  rw [mat,det_mul,det_mul,show M.det=0 from h]; ring
theorem generic (r : ℝ) (hr : 0<r)
    (analytic : ∀ n,AnalyticOn ℝ (fun K => R K n) (Set.Ioo (0:ℝ) r)) :
    ∃ E : Set ℝ,E.Countable ∧ ∀ K∈Set.Ioo (0:ℝ) r,K∉E → ∀ m warm : ℕ,
      ∀ (F : Type*) [Field F] [Algebra ℝ F],
      ¬ ∃ (T : Matrix (Fin m) (Fin m) F) (a b : Fin m → F),
        ∀ n,algebraMap ℝ F (R K (warm+n))=FieldRank105.prop m T a b n := by
  classical
  choose X Y far cert using freeze r hr
  let I := Set.Ioo (0:ℝ) r
  let Z := fun m B => zeros I (minor R (X m B) (Y m B))
  have count (m B : ℕ) : (Z m B).Countable := countable_zeros I isPreconnected_Ioo _
    (analytic_minor R I analytic _ _) (cert m B)
  refine ⟨⋃ m,⋃ B,Z m B,Set.countable_iUnion (fun m => Set.countable_iUnion (count m)),?_⟩
  intro K hK out m B F _ _ hyp
  have non : minor R (X m B) (Y m B) K≠0 := fun h =>
    out (Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨B,⟨hK,h⟩⟩⟩)
  let U := X m B
  let V := Y m B
  let M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j => R K (U i+V j)
  let f := algebraMap ℝ F
  have hd : (M.map f).det≠0 := by
    rw [show (M.map f).det=f M.det from (f.map_det _).symm]
    exact fun h => non (f.injective (h.trans f.map_zero.symm))
  obtain ⟨T,a,b,h⟩ := hyp
  let A := fun i => Matrix.vecMul a (T^(U i-B))
  let Q := fun j i => ((T^(V i)).mulVec b) j
  apply FieldRank105.nonfactor hd A Q
  funext i j
  have hh := h (U i-B+V j)
  have hfar : B≤U i := far m B i
  rw [show B+(U i-B+V j)=U i+V j by omega] at hh
  change f (R K (U i+V j)) = dotProduct (A i) (fun k => Q k j)
  rw [hh]
  simp only [FieldRank105.prop,pow_add,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,A,Q]
end
end GenericTemp105

#print axioms GenericTemp105.generic