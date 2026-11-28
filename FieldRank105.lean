import FreeState105
namespace FieldRank105
open Filter Matrix TransferLimit104 PhysicalScale105 FreeState105
open scoped Topology
noncomputable section

def stride (K : ℝ) := ⌊(Real.tanh K)⁻¹⌋₊
def site (K : ℝ) {m : ℕ} (i : Fin (m+1)) := stride K*(i.val+1)
def sample (m : ℕ) (K : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun i j => correlation K (site K i+site K j)/(Real.tanh K)^(site K i+site K j)

theorem witness (m : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε → (sample m K).det≠0 := by
  let L := 𝓝[>] (0:ℝ)
  obtain ⟨hn,hu,hs,pos⟩ := Interval105.floor_data
  have det := eventual_det L m (fun i => (i:ℝ)+1) (fun _ => by positivity)
    (fun i j hij => by apply add_lt_add_right; exact_mod_cast hij) (sample m)
  have ev : ∀ᶠ K in L,(sample m K).det≠0 := by
    apply det
    intro i j
    let k := fun K => site K i+site K j
    let s : ℝ := ((i.val:ℝ)+1)+((j.val:ℝ)+1)
    have ht : Tendsto (fun K => k K+1) L atTop := by
      apply tendsto_atTop_mono (f:=stride) _ hn
      intro K
      dsimp [k,site]
      nlinarith only [Nat.mul_le_mul_left (stride K) (show 1≤i.val+1 by omega),Nat.zero_le (stride K*(j.val+1))]
    have cv : Tendsto (fun K => ((k K+1:ℕ):ℝ)*Real.tanh K) L (𝓝 s) := by
      convert (hs.mul_const s).add hu using 1
      · funext z; dsimp [k,s,site,stride]; push_cast; ring
      · ring
    apply scaling L k id (fun K => correlation K (k K)) s (s+1) ht hu cv
    · filter_upwards [pos,cv.eventually (gt_mem_nhds (show s<s+1 by linarith))] with z p h using ⟨p,h.le⟩
    · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with z h using exists_free z (le_of_lt h) _
  obtain ⟨ε,he,ha⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.mp ev
  exact ⟨ε,he,fun K h hK => ha ⟨h,hK⟩⟩

variable {F : Type*} [Field F]
def prop (m : ℕ) (T : Matrix (Fin m) (Fin m) F) (a b : Fin m → F) (n : ℕ) :=
  dotProduct a ((T^n).mulVec b)

theorem nonfactor {m : ℕ} {H : Matrix (Fin (m+1)) (Fin (m+1)) F} (det : H.det≠0)
    (L : Matrix (Fin (m+1)) (Fin m) F) (R : Matrix (Fin m) (Fin (m+1)) F) : H≠L*R := by
  rintro rfl
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  have injective := Matrix.mulVec_injective_iff_isUnit.mpr unit
  have ri : Function.Injective R.mulVecLin := by
    intro u v h
    apply injective
    simpa only [←Matrix.mulVec_mulVec] using congrArg L.mulVec h
  have bad := LinearMap.finrank_le_finrank_of_injective ri
  simp at bad

theorem exclude_tail [Algebra ℝ F] (m : ℕ) (K : ℝ) (B : ℕ) (hb : B≤stride K)
    (det : (sample m K).det≠0) :
    ¬ ∃ (T : Matrix (Fin m) (Fin m) F) (a b : Fin m → F),
      ∀ n,algebraMap ℝ F (correlation K (B+n))=prop m T a b n := by
  let f := algebraMap ℝ F
  let H := (sample m K).map f
  have hd : H.det≠0 := by rw [show H.det=f (sample m K).det from (f.map_det _).symm]; exact fun ez => det (f.injective (ez.trans f.map_zero.symm))
  rintro ⟨T,a,b,h⟩
  let u := f (Real.tanh K)
  let t := fun i : Fin (m+1) => site K i
  let L := fun i : Fin (m+1) => (u^(t i))⁻¹ • Matrix.vecMul a (T^(t i-B))
  let R := fun j i => (((u^(t i))⁻¹) • (T^(t i)).mulVec b) j
  apply nonfactor hd L R
  funext i j
  have ti : B≤t i := hb.trans (Nat.le_mul_of_pos_right _ (by omega : 0<i.val+1))
  have h' := h ((t i-B)+t j)
  rw [show B+(t i-B+t j)=t i+t j by omega] at h'
  change f (correlation K (t i+t j)/(Real.tanh K)^(t i+t j)) = dotProduct (L i) (fun k => R k j)
  rw [map_div₀,map_pow,h']
  change prop m T a b (t i-B+t j)/u^(t i+t j)=dotProduct (_ • _) (_ • _)
  rw [smul_dotProduct,dotProduct_smul]
  simp only [prop,pow_add,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem interval (m : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
    ∀ (F : Type*) [Field F] [Algebra ℝ F],∀ B≤stride K,
      ¬ ∃ (T : Matrix (Fin m) (Fin m) F) (a b : Fin m → F),
        ∀ n,algebraMap ℝ F (correlation K (B+n))=prop m T a b n := by
  obtain ⟨ε,hε,hK⟩ := witness m
  exact ⟨ε,hε,fun K hp ht F _ _ B hB => exclude_tail m K B hB (hK K hp ht)⟩

end
end FieldRank105

#print axioms FieldRank105.interval



