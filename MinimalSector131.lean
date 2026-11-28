import SlabFailure131
import MinVolume131

namespace MinimalSector131
open scoped BigOperators
open Sparse57 (Point)
open AnimalSize131 FiberSize131 Place131 Catalogue131 SlabOrder131 SlabFailure131 CatalogValue131
noncomputable section

def box (r : ℕ) : Finset Point :=
  let a:=Finset.Icc (0:ℤ) (r:ℤ)
  a ×ˢ (a ×ˢ a)

def touches (r : ℕ) (s : Finset Point) :=
  ∀ d : Fin 3, (∃ p∈s,axis d p=0) ∧ (∃ p∈s,axis d p=(r:ℤ))

/-- Orientations are retained. The minimal bounding corner is fixed at the origin. -/
def objects (r : ℕ) := by
  classical exact ((box r).powersetCard (3*r+1)).filter (fun s => Grow s ∧ touches r s)

theorem box_point {r : ℕ} {p : Point} :
    p∈box r ↔ ∀ d,0≤axis d p ∧ axis d p≤r := by
  simp only [box,Finset.mem_product,Finset.mem_Icc]
  constructor
  · rintro ⟨hx,hy,hz⟩ d; fin_cases d <;> assumption
  · intro h; exact ⟨h 0,h 1,h 2⟩

theorem extents {r : ℕ} {s : Finset Point} (h : s.Nonempty) :
    (s⊆box r ∧ touches r s) ↔ ∀ d,lo s h (axis d)=0 ∧ hi s h (axis d)=(r:ℤ) := by
  constructor
  · rintro ⟨sub,all⟩ d
    obtain ⟨p,hp,p0⟩ := (all d).1
    obtain ⟨q,hq,qr⟩ := (all d).2
    obtain ⟨u,hu,ue⟩ := lo_hit s h (axis d)
    obtain ⟨v,hv,ve⟩ := hi_hit s h (axis d)
    have low := below hp (axis d)
    have high := above hq (axis d)
    have left := (box_point.mp (sub hu) d).1
    have right := (box_point.mp (sub hv) d).2
    omega
  · intro e
    constructor
    · intro p hp
      apply box_point.mpr
      intro d
      exact ⟨(e d).1 ▸ below hp (axis d),(e d).2 ▸ above hp (axis d)⟩
    · intro d
      exact ⟨(e d).1 ▸ lo_hit s h (axis d),(e d).2 ▸ hi_hit s h (axis d)⟩

theorem widths {r : ℕ} {s : Finset Point} (ne : s.Nonempty) :
    (corner s ne=0 ∧ ∀ d,span s ne (axis d)=r+1) ↔ (s⊆box r ∧ touches r s) := by
  rw [extents ne]
  constructor
  · rintro ⟨base,sz⟩ d
    have low : lo s ne (axis d)=0 := by
      fin_cases d
      · exact congrArg Place131.X base
      · exact congrArg Place131.Y base
      · exact congrArg Place131.Z base
    have len:=sz d
    rw [span,low,sub_zero] at len
    obtain ⟨p,hp⟩ := ne
    have hle := (below hp (axis d)).trans (above hp (axis d))
    rw [low] at hle
    have cast := Int.toNat_of_nonneg (show 0≤hi s ⟨p,hp⟩ (axis d)+1 by omega)
    exact ⟨low,by omega⟩
  · intro h
    constructor
    · change (lo s ne (axis 0),lo s ne (axis 1),lo s ne (axis 2))=(0,0,0)
      rw [(h 0).1,(h 1).1,(h 2).1]
    · intro d; simp [span,(h d).1,(h d).2]

theorem members (r : ℕ) (s : Finset Point) : s∈objects r ↔
    s⊆box r ∧ s.card=3*r+1 ∧ Grow s ∧ touches r s := by
  simp only [objects,Finset.mem_filter,Finset.mem_powersetCard,and_assoc]

theorem face_widths (r : ℕ) {s : Finset Point} (hs : s∈firstShapes r) :
    s⊆box r ∧ touches r s := by
  classical
  obtain ⟨cat,wd,_,_⟩ := Finset.mem_filter.mp hs
  obtain ⟨ne,norm,cut⟩ := mem_catalog.mp cat
  have h := (widths (r:=r) ne).mp
  apply h
  refine ⟨norm,?_⟩
  simp only [wide,dim,dif_pos ne] at wd
  unfold order at cut
  intro d
  fin_cases d
  · change span s ne X=r+1; omega
  · change span s ne Y=r+1; omega
  · change span s ne Z=r+1; omega

theorem realizes {r : ℕ} {s : Finset Point} (hs : s∈objects r) : s∈firstShapes r := by
  classical
  obtain ⟨sub,size,g,t⟩ := (members _ _).mp hs
  have ne := inhabited g
  obtain ⟨norm,w⟩ := (widths ne).mpr ⟨sub,t⟩
  have x : span s ne X=r+1 := w 0
  have y : span s ne Y=r+1 := w 1
  have z : span s ne Z=r+1 := w 2
  have sum : MinVolume131.spanSum s (inhabited g)=(r+1)*3 := by
    unfold MinVolume131.spanSum; rw [x,y,z]; omega
  have cost := MinVolume131.minimum_perimeter g (by rw [sum]; omega)
  rw [sum] at cost
  apply Finset.mem_filter.mpr
  refine ⟨mem_catalog.mpr ⟨ne,norm,?_⟩,?_,g,?_⟩
  · rw [x,y,z]; unfold order; omega
  · simp [wide,dim,ne,x,y,z]
  · unfold order; omega
end
end MinimalSector131
