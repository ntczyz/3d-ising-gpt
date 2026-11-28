import RectMono130
import FreeState105

namespace CofinalBox130
open scoped BigOperators
open Sparse57 (Point)
open Incident102 (Edge tip)
open RectGas130 RectMono130
open CoreGeometry105 (level)
open CoreBox105 (footprint induced retract)
open Filter
noncomputable section

def box (l : Nat) : Finset Point :=
  (Finset.Icc (-(l:ℤ)) (l+1)) ×ˢ (Finset.Icc (-(l:ℤ)) l ×ˢ Finset.Icc (-(l:ℤ)) l)
theorem mem_box (l : Nat) (i j k : Int) : (i,j,k)∈box l ↔
    (-(l:ℤ)≤i ∧ i≤l+1) ∧ (-(l:ℤ)≤j ∧ j≤l) ∧ (-(l:ℤ)≤k ∧ k≤l) := by simp [box]
theorem cofinal : Tendsto box atTop atTop := by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro i j hij x hx
    rcases x with ⟨a,b,c⟩
    simp only [mem_box] at *
    omega
  · rintro ⟨a,b,c⟩
    use a.natAbs+b.natAbs+c.natAbs
    rw [mem_box]
    omega

def project (l : Nat) (q : C) : Point := ((q.1:ℤ)-l,(q.2.1:ℤ)-l,(q.2.2:ℤ)-l)
def project_mem (l : Nat) (q : C) (h : InBox (dimX l) (dim l) (dim l) q) : project l q∈box l := by
  rcases q with ⟨i,j,k⟩
  simp only [InBox,dimX,dim] at h
  simp only [project,mem_box]
  omega
def direction : Bond → Fin 3
  | .x _ _ _ => 0 | .y _ _ _ => 1 | .z _ _ _ => 2
def bedge (l : Nat) (b : Bond) : Edge := (project l (lower b),direction b)
theorem pro_tip (l : Nat) (b : Bond) : tip (bedge l b)=project l (upper b) := by
  cases b <;> simp [bedge,tip,project,lower,upper,direction] <;> omega
def emap (l : Nat) : Bond ↪ Edge where
  toFun := bedge l
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all [bedge,project,lower,direction]

theorem edges (l : Nat) : (sites (dimX l) (dim l) (dim l)).map (emap l)=induced (box l) := by
  ext e
  rw [Finset.mem_map,CoreBox105.induced_spec]
  constructor
  · rintro ⟨b,h,rfl⟩
    exact ⟨project_mem _ _ (valid h).1,pro_tip l b ▸ project_mem _ _ (valid h).2⟩
  · rcases e with ⟨⟨i,j,k⟩,t⟩
    have same (s : Int) (h : -(l:ℤ)≤s) : (((s+l).toNat:Nat):ℤ)-l=s := by rw [Int.toNat_of_nonneg (show 0≤s+l by omega)]; omega
    fin_cases t
    · intro ⟨a,b⟩
      simp [tip,mem_box] at a b
      have hi := same _ a.1.1
      have hj := same _ a.2.1.1
      have hk := same _ a.2.2.1
      use Bond.x (i+l).toNat (j+l).toNat (k+l).toNat
      exact ⟨(sites_x _ _ _ _ _ _).2 (by unfold dimX dim; omega),
        by simp [emap,bedge,lower,project,direction,same _ a.1.1,same _ a.2.1.1,same _ a.2.2.1]⟩
    · intro ⟨a,b⟩
      simp [tip,mem_box] at a b
      have hi := same _ a.1.1
      have hj := same _ a.2.1.1
      have hk := same _ a.2.2.1
      use Bond.y (i+l).toNat (j+l).toNat (k+l).toNat
      exact ⟨(sites_y _ _ _ _ _ _).2 (by unfold dimX dim; omega),
        by simp [emap,bedge,lower,project,direction,same _ a.1.1,same _ a.2.1.1,same _ a.2.2.1]⟩
    · intro ⟨a,b⟩
      simp [tip,mem_box] at a b
      have hi := same _ a.1.1
      have hj := same _ a.2.1.1
      have hk := same _ a.2.2.1
      use Bond.z (i+l).toNat (j+l).toNat (k+l).toNat
      exact ⟨(sites_z _ _ _ _ _ _).2 (by unfold dimX dim; omega),
        by simp [emap,bedge,lower,project,direction,same _ a.1.1,same _ a.2.1.1,same _ a.2.2.1]⟩

def boxVertex (l : Nat) : vertices (dimX l) (dim l) (dim l) ↪ box l where
  toFun v := ⟨project l (v.1.val,v.2.1.val,v.2.2.val),project_mem _ _ (by
    exact ⟨Nat.le_of_lt_succ v.1.isLt,Nat.le_of_lt_succ v.2.1.isLt,Nat.le_of_lt_succ v.2.2.isLt⟩)⟩
  inj' := by
    rintro ⟨i,j,k⟩ ⟨a,b,c⟩ heq
    have eqn := congrArg Subtype.val heq
    simp only [project,Prod.mk.injEq,sub_left_inj,Nat.cast_inj] at eqn
    exact Prod.ext (Fin.ext eqn.1) (Prod.ext (Fin.ext eqn.2.1) (Fin.ext eqn.2.2))
theorem box_point (l : Nat) (q : C) (h : InBox (dimX l) (dim l) (dim l) q) :
    (boxVertex l (point (dimX l) (dim l) (dim l) q)).val=project l q := by
  rcases q with ⟨i,j,k⟩
  rcases h with ⟨hi,hj,hk⟩
  simp [boxVertex,point,hi,hj,hk]

theorem identify (l : Nat) (K : ℝ) (full : footprint 1⊆box l) :
    centerCorr l (Real.exp (-2*K))=PhysicalScale105.box (box l) 1 K := by
  let D := box l
  let o : D := ⟨level 0 0,full (by simp [footprint])⟩
  let A := fun e : Edge => retract D o e.1
  let B := fun e : Edge => retract D o (tip e)
  let dims := dim l
  let dimx := dimX l
  let E := sites dimx dims dims
  let L := left dimx dims dims
  let R := right dimx dims dims
  let j := boxVertex l
  have la (e : Bond) (he : e∈E) : j (L e)=(A ∘ emap l) e := by
    apply Subtype.ext
    exact (box_point l _ (valid he).1).trans (CoreBox105.inside o (project_mem _ _ (valid he).1)).symm
  have rb (e : Bond) (he : e∈E) : j (R e)=(B ∘ emap l) e := by
    apply Subtype.ext
    have mem : tip (bedge l e)∈D := pro_tip l e ▸ project_mem _ _ (valid he).2
    exact (box_point l _ (valid he).2).trans ((pro_tip l e).symm.trans (CoreBox105.inside o mem).symm)
  have org : j (L (mark l))=retract D o (level 0 0) := by
    rw [la _ (mark_valid l)]
    dsimp [A,emap,bedge,direction,project,mark,lower,level]
    simp
    rfl
  have dst : j (R (mark l))=retract D o (level 1 0) := by
    rw [rb _ (mark_valid l)]
    dsimp [B,emap,bedge,direction,project,mark,lower,level,tip]
    simp
    rfl
  have emb := GibbsMono105.corr_embed E L R (A ∘ emap l) (B ∘ emap l) j la rb K (L (mark l)) (R (mark l))
  rw [org,dst,←rename] at emb
  rw [show E.map (emap l)=induced D from edges l] at emb
  rw [centerCorr,as_gibbs _ _ _ K _ (mark_valid l),PhysicalScale105.box,dif_pos full]
  exact emb

theorem infinite (K : ℝ) (hk : 0≤K) :
    Tendsto (fun l => centerCorr l (Real.exp (-2*K))) atTop (nhds (FreeState105.correlation K 1)) := by
  have cv := (FreeState105.exists_free K hk 1).comp cofinal
  apply cv.congr'
  have full := (Filter.tendsto_atTop.mp cofinal) (footprint 1)
  filter_upwards [full] with l hl
  exact (identify l K hl).symm

theorem true_limit {w : ℝ} (hw : 0<w) (h1 : w≤1) :
    centerLimit w=FreeState105.correlation (coupling w) 1 := by
  obtain ⟨hk,hx⟩ := coupling_spec hw h1
  have tr := infinite (coupling w) hk
  rw [hx] at tr
  exact tendsto_nhds_unique (center_tendsto hw h1) tr

end
end CofinalBox130
