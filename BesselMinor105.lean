import BesselEntire105
namespace BesselMinor105
open BesselEntire105 PoleRank105 Filter
open scoped Topology
noncomputable section
theorem positive (x : ℝ) : 0<RealGram104.value x := by
  have h := le_tsum (RealGram104.atoms x) 0 (fun _ _ => sq_nonneg _)
  have g : 1 ≤ ∑' n,(CutBessel104.atom x n)^2 := by simpa [CutBessel104.atom] using h
  exact sq_pos_of_pos (lt_of_lt_of_le zero_lt_one g)
theorem isolated : ∃ z : ℂ, B z=0 ∧ ∃ r : ℝ,0<r ∧ ∀ w : ℂ, w≠z → ‖w-z‖<r → B w≠0 := by
  obtain ⟨z,hz⟩ := zero
  refine ⟨z,hz,?_⟩
  have q := (an z).eventually_eq_zero_or_eventually_ne_zero
  rcases q with bad|good
  · have eqn := AnalyticOn.eq_of_eventuallyEq (f:=B) (g:=fun _ : ℂ => 0)
          (fun w _ => an w) (fun _ _ => analyticAt_const) bad
    have h := congrFun eqn ((0:ℝ):ℂ)
    rw [realValue] at h
    exact False.elim ((Complex.ofReal_ne_zero.mpr (positive 0).ne') h)
  · obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp good
    exact ⟨r,hr,fun w hn hd => sub ⟨by simpa [Metric.mem_ball,dist_eq_norm] using hd,hn⟩⟩

theorem ray (a : ℝ) : ∃ᶠ z in 𝓝[≠] (a:ℂ), z∈Complex.ofReal '' (Set.Ioi a) := by
  by_contra h
  have nh : {z : ℂ | z∉Complex.ofReal '' (Set.Ioi a)}∈𝓝[≠] (a:ℂ) := Classical.not_not.mp h
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp nh
  let t := a+r/2
  have gt : a<t := by dsimp [t]; linarith
  have dif : ((t:ℂ)-(a:ℂ))=((r/2:ℝ):ℂ) := by dsimp [t]; push_cast; ring
  have hd : dist (t:ℂ) (a:ℂ)<r := by rw [dist_eq_norm,dif,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]; linarith
  exact sub ⟨hd,fun h => gt.ne' (Complex.ofReal_injective h)⟩ ⟨t,gt,rfl⟩

theorem sample (m : ℕ) : ∃ x y : Fin m → ℝ,(∀ i,0<x i) ∧ (∀ i,0<y i) ∧
    Matrix.det (fun i j => (RealGram104.value (x i+y j))⁻¹)≠0 := by
  obtain ⟨z,hz,r,hr,isol⟩ := isolated
  let e := r/((m:ℝ)+1)
  let a := fun i : Fin m => e*((i.val:ℝ)+1)
  have ep : 0<e := by dsimp [e]; positivity
  have bounds (i : Fin m) : 0<a i ∧ a i<r := by
    refine ⟨by dsimp [a]; positivity,?_⟩
    have hm : (i.val:ℝ)<m := by exact_mod_cast i.isLt
    have er : e*((m:ℝ)+1)=r := by dsimp [e]; field_simp
    rw [←er]; exact mul_lt_mul_of_pos_left (by linarith) ep
  let A := fun w : ℂ => (fun i j => B (w+((a i-a j:ℝ):ℂ)) : M m)
  have analytic (w : ℂ) (i j : Fin m) : AnalyticAt ℂ (fun t => A t i j) w :=
    (an _).comp ((analyticAt_id ℂ w).add analyticAt_const)
  have diagonal (i : Fin m) : A z i i=0 := by simp [A,hz]
  have off (i j : Fin m) (neq : i≠j) : A z i j≠0 := by
    have ne : a i≠a j := by
      dsimp [a]; exact fun h => neq (Fin.ext (by exact_mod_cast add_right_cancel (mul_left_cancel₀ ep.ne' h)))
    apply isol
    · simpa [Complex.ofReal_eq_zero,sub_eq_zero] using ne
    · rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      constructor <;> linarith [(bounds i).1,(bounds i).2,(bounds j).1,(bounds j).2]
  have nz (w : ℂ) (hw : w∈Complex.ofReal '' (Set.Ioi r)) (i j : Fin m) : A w i j≠0 := by
    obtain ⟨t,_,rfl⟩ := hw
    change B ((t:ℂ)+((a i-a j:ℝ):ℂ))≠0
    rw [←Complex.ofReal_add,realValue]; exact Complex.ofReal_ne_zero.mpr (positive _).ne'
  obtain ⟨w,⟨t,ht,rfl⟩,hw⟩ := witness A analytic z (r:ℂ) _ (ray r) diagonal off nz
  refine ⟨a,fun j => t-a j,fun i => (bounds i).1,fun j => sub_pos.mpr ((bounds j).2.trans ht),?_⟩
  let H : Matrix (Fin m) (Fin m) ℝ := fun i j => (RealGram104.value (a i+(t-a j)))⁻¹
  have eqn : reciprocal (A (t:ℂ)) = H.map (algebraMap ℝ ℂ) := by
    ext i j
    change (B ((t:ℂ)+((a i-a j:ℝ):ℂ)))⁻¹=((RealGram104.value (a i+(t-a j)))⁻¹:ℝ)
    rw [←Complex.ofReal_add,show t+(a i-a j)=a i+(t-a j) by ring,realValue,Complex.ofReal_inv]
  intro h
  change (reciprocal (A (t:ℂ))).det ≠ 0 at hw
  rw [eqn,show (H.map (algebraMap ℝ ℂ)).det=(algebraMap ℝ ℂ) H.det from ((algebraMap ℝ ℂ).map_det _).symm,show H.det=0 from h,map_zero] at hw
  exact hw rfl
end
end BesselMinor105
#print axioms BesselMinor105.sample
