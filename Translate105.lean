import CubicSquare105
namespace Translate105
open Sparse57 (Point)
open Incident102 (Edge tip sign)
open CoreBox105 FreeState105 GraphSources105 Filter BigOperators
open CoreGeometry105 (level)
noncomputable section

def shift (h : ℤ) : Point ≃ Point where
  toFun v := (v.1+h,v.2)
  invFun v := (v.1-h,v.2)
  left_inv _ := by simp
  right_inv _ := by simp

def shifted (h : ℤ) (D : Finset Point) := D.image (shift h)
def edge (h : ℤ) : Edge ≃ Edge := (shift h).prodCongr (Equiv.refl _)

theorem shift_tip (h : ℤ) (e : Edge) : tip (edge h e)=shift h (tip e) := by
  rcases e with ⟨⟨x,y,z⟩,i⟩; fin_cases i <;> simp [edge,shift,tip]
  omega

theorem mapped (h : ℤ) (D : Finset Point) : induced (shifted h D)=(induced D).image (edge h) := by
  ext e
  obtain ⟨v,rfl⟩ := (edge h).surjective e
  rw [induced_spec,shift_tip]
  change ((shift h v.1 ∈ D.image (shift h)) ∧ (shift h (tip v)∈D.image (shift h))) ↔ _
  simp [induced_spec]

def site (h : ℤ) (D : Finset Point) : ↥D ≃ ↥(shifted h D) where
  toFun p := ⟨shift h p.val,Finset.mem_image_of_mem _ p.property⟩
  invFun p := ⟨(shift h).symm p.val,by
    obtain ⟨q,hq,e⟩ := Finset.mem_image.mp p.property
    rw [←e,Equiv.symm_apply_apply]; exact hq⟩
  left_inv _ := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)

def weight (D : Finset Point) (o : D) (K : ℝ) (σ : D → Bool) :=
  Real.exp (K*∑ e∈induced D,sign (σ (retract D o e.1))*sign (σ (retract D o (tip e))))

def pair (D : Finset Point) (o x y : D) (K : ℝ) :=
  (∑ σ : D → Bool,sign (σ x)*sign (σ y)*weight D o K σ)/(∑ σ : D → Bool,weight D o K σ)

theorem as_gibbs (D : Finset Point) (o x y : D) (K : ℝ) :
    pair D o x y K=GibbsMono105.corr (induced D) (fun e => retract D o e.1)
    (fun e => retract D o (tip e)) K (ends x y) := by
  simp only [pair,weight,GibbsMono105.corr,gibbs,one_edge]
  simp [chi]

theorem weight_shift (h : ℤ) (D : Finset Point) (o : D) (o' : shifted h D) (K : ℝ) (σ : shifted h D → Bool) :
    weight (shifted h D) o' K σ=weight D o K (σ ∘ site h D) := by
  unfold weight
  rw [mapped,Finset.sum_image (fun _ _ _ _ hh => (edge h).injective hh)]
  congr 2
  apply Finset.sum_congr rfl
  intro e he
  have both := (induced_spec D e).1 he
  have atp (v : Point) (hv : v∈D) : retract (shifted h D) o' (shift h v)=site h D (retract D o v) := by
    apply Subtype.ext
    exact (inside o' (Finset.mem_image_of_mem (shift h) hv)).trans (congrArg (shift h) (inside o hv)).symm
  change sign (σ (retract _ o' (shift h e.1)))*sign (σ (retract _ o' (tip (edge h e))))=_
  rw [shift_tip,atp _ both.1,atp _ both.2]; rfl

theorem pair_shift (h : ℤ) (D : Finset Point) (o x y : D) (o' : shifted h D) (K : ℝ) :
    pair (shifted h D) o' (site h D x) (site h D y) K=pair D o x y K := by
  let e := Equiv.arrowCongr (site h D).symm (Equiv.refl Bool)
  unfold pair
  simp_rw [weight_shift h D o o' K]
  congr 1
  · exact Equiv.sum_comp e (fun σ => sign (σ x)*sign (σ y)*weight D o K σ)
  · exact Equiv.sum_comp e (weight D o K)

theorem cofinal (h : ℤ) : Tendsto (shifted h) atTop atTop := by
  apply tendsto_atTop.mpr
  intro D
  filter_upwards [eventually_ge_atTop (D.image (shift h).symm)] with F hF
  intro v hv
  exact Finset.mem_image.mpr ⟨(shift h).symm v,hF (Finset.mem_image_of_mem _ hv),Equiv.apply_symm_apply _ _⟩

def point (i : ℤ) : Point := (i,0)
def entry (D : Finset Point) (i j : ℕ) (K : ℝ) :=
  if z : point 0∈D then if a : point (-(i:ℤ))∈D then if b : point j∈D then
    pair D ⟨_,z⟩ ⟨_,a⟩ ⟨_,b⟩ K else 0 else 0 else 0

set_option maxHeartbeats 800000 in
theorem pair_limit (i j : ℕ) (K : ℝ) (hk : 0≤K) :
    Tendsto (fun D => entry D i j K) atTop (nhds (correlation K (i+j))) := by
  have cv := (exists_free K hk (i+j)).comp (cofinal (i:ℤ))
  apply cv.congr'
  have along := (cofinal (i:ℤ)).eventually (eventually_ge_atTop (footprint (i+j)))
  filter_upwards [along,eventually_ge_atTop ({point 0,point (-(i:ℤ)),point j} : Finset Point)] with D hf hd
  have hz : point 0∈D := hd (by simp)
  have ha : point (-(i:ℤ))∈D := hd (by simp)
  have hb : point j∈D := hd (by simp)
  change footprint (i+j) ⊆ shifted (i:ℤ) D at hf
  simp only [Function.comp_apply]
  rw [PhysicalScale105.box,dif_pos hf,entry,dif_pos hz,dif_pos ha,dif_pos hb]
  let o' : shifted (i:ℤ) D := ⟨level 0 0,hf (by simp [footprint])⟩
  let x : D := ⟨_,ha⟩
  let y : D := ⟨_,hb⟩
  have sx : site (i:ℤ) D x=retract _ o' (level 0 0) := by
    apply Subtype.ext
    rw [inside _ o'.property]
    simp [site,shift,x,point,level]
  have sy : site (i:ℤ) D y=retract _ o' (level (i+j) 0) := by
    apply Subtype.ext
    rw [inside _ (hf (by simp [footprint]))]
    simp [site,shift,y,point,level,add_comm]
  have fin := pair_shift (i:ℤ) D ⟨_,hz⟩ x y o' K
  rw [sx,sy,as_gibbs] at fin
  exact fin

theorem symmetric_limit (i j : ℕ) (K : ℝ) (hk : 0≤K) :
    Tendsto (fun D => entry (CubicMirror105.symmetric D) i j K) atTop (nhds (correlation K (i+j))) :=
  (pair_limit i j K hk).comp (tendsto_atTop_mono (f:=id) (fun D => CubicMirror105.contains D) tendsto_id)

end
end Translate105




