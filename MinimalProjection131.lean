import AnimalSize131

namespace MinimalProjection131
open Sparse57 (Point)
open FiberSize131 AnimalSize131
open Incident102 (Edge tip)
open scoped BigOperators

def Tight (s : Finset (ℤ×ℤ)) := (s.image Prod.fst).card+(s.image Prod.snd).card=s.card+1
def RectangleFree (s : Finset (ℤ×ℤ)) := ∀ a b c d,
    (a,c)∈s → (a,d)∈s → (b,c)∈s → (b,d)∈s → a=b ∨ c=d

theorem old_corner {s : Finset (ℤ×ℤ)} {p : ℤ×ℤ} (fresh : p.1∉s.image Prod.fst ∨ p.2∉s.image Prod.snd)
    {a b c d : ℤ} (ab : a≠b) (cd : c≠d) (ac : (a,c)∈insert p s)
    (ad : (a,d)∈insert p s) (bc : (b,c)∈insert p s) : (a,c)∈s := by
  rcases Finset.mem_insert.mp ac with eqn|hit
  · subst p
    have r : (a,d)∈s := (Finset.mem_insert.mp ad).resolve_left (fun e => cd (congrArg Prod.snd e).symm)
    have t : (b,c)∈s := (Finset.mem_insert.mp bc).resolve_left (fun e => ab (congrArg Prod.fst e).symm)
    exact False.elim (fresh.elim (fun h => h (Finset.mem_image.mpr ⟨(a,d),r,rfl⟩))
      (fun h => h (Finset.mem_image.mpr ⟨(b,c),t,rfl⟩)))
  · exact hit

theorem no_rectangle {s : Finset (ℤ×ℤ)} (g : Projection130.Grow s) (h : Tight s) : RectangleFree s := by
  induction g with
  | single p =>
    intro a b c d ac _ bc _
    exact Or.inl (congrArg Prod.fst ((Finset.mem_singleton.mp ac).trans (Finset.mem_singleton.mp bc).symm))
  | @add s g p step ih =>
    by_cases e : p∈s
    · simpa only [Finset.insert_eq_of_mem e] using ih (by simpa only [Finset.insert_eq_of_mem e] using h)
    · have fresh : p.1∉s.image Prod.fst ∨ p.2∉s.image Prod.snd := by
        by_contra! old
        have size := Projection130.projection_count _ g
        simp only [Tight,Finset.image_insert,Finset.card_insert_of_not_mem e,
          Finset.insert_eq_of_mem old.1,Finset.insert_eq_of_mem old.2] at h
        omega
      have smaller : Tight s := by
        have l := Finset.card_insert_le p.1 (s.image Prod.fst)
        have r := Finset.card_insert_le p.2 (s.image Prod.snd)
        have old := Projection130.projection_count _ g
        simp only [Tight,Finset.image_insert,Finset.card_insert_of_not_mem e] at h
        unfold Tight
        rcases step with hit|hit <;> rw [Finset.insert_eq_of_mem hit] at h <;> omega
      intro a b c d ac ad bc bd
      by_cases ab : a=b
      · exact Or.inl ab
      by_cases cd : c=d
      · exact Or.inr cd
      exact ih smaller a b c d (old_corner fresh ab cd ac ad bc)
        (old_corner fresh ab (Ne.symm cd) ad ac bd) (old_corner fresh (Ne.symm ab) cd bc bd ac)
        (old_corner fresh (Ne.symm ab) (Ne.symm cd) bd bc ad)

def layersTotal (s : Finset Point) := (layers s 0).card+(layers s 1).card+(layers s 2).card

theorem tight_planes {s : Finset Point} (g : Grow s)
    (eqn : CubicSupport131.per s+6=4*layersTotal s) (d : Fin 3) : Tight (proj s d) := by
  have h0 := Projection130.projection_count _ (planar g 0)
  have h1 := Projection130.projection_count _ (planar g 1)
  have h2 := Projection130.projection_count _ (planar g 2)
  have h3 := projections s
  simp [proj,Finset.image_image,face,Function.comp_def,Fin.sum_univ_succ] at h0 h1 h2 h3
  change CubicSupport131.per s+6=4*((s.image (fun p : Point => p.1)).card+
    (s.image (fun p : Point => p.2.1)).card+(s.image (fun p : Point => p.2.2)).card) at eqn
  fin_cases d <;> simp [Tight,proj,Finset.image_image,face,Function.comp_def] <;> omega

/- The cyclic order is the same as in the three planar projections. -/
def CyclicFree (s : Finset Point) := ∀ d : Fin 3,RectangleFree (proj s d)

theorem two_levels {s : Finset Point} {f : Point → ℤ×ℤ} (free : RectangleFree (s.image f))
    {p q r v : Point} (hp : p∈s) (hq : q∈s) (hr : r∈s) (hv : v∈s)
    {a b c d : ℤ} (p0 : f p=(a,c)) (q0 : f q=(a,d)) (r0 : f r=(b,c)) (v0 : f v=(b,d)) :
    a=b ∨ c=d :=
  free a b c d (p0 ▸ Finset.mem_image_of_mem f hp) (q0 ▸ Finset.mem_image_of_mem f hq)
    (r0 ▸ Finset.mem_image_of_mem f hr) (v0 ▸ Finset.mem_image_of_mem f hv)

def internal (s : Finset Point) : Finset Edge := (s ×ˢ Finset.univ).filter fun e => tip e∈s
def index (e : Edge) := (e.2,axis e.2 e.1)

theorem unique_edges {s : Finset Point} (free : CyclicFree s) {e f : Edge}
    (he : e∈internal s) (hf : f∈internal s) (cut : index e=index f) : e=f := by
  obtain ⟨⟨x,y,z⟩,d⟩ := e
  obtain ⟨⟨i,j,k⟩,v⟩ := f
  have sameDir : d=v := congrArg Prod.fst cut
  subst v
  have sameAx := congrArg Prod.snd cut
  obtain ⟨ep,et⟩ := Finset.mem_filter.mp he
  obtain ⟨fp,ft⟩ := Finset.mem_filter.mp hf
  have hp := (Finset.mem_product.mp ep).1
  have hq := (Finset.mem_product.mp fp).1
  fin_cases d
  · change x=i at sameAx
    subst i
    have ey := two_levels (free 2) hp hq et ft (a:=x) (b:=x+1) (c:=y) (d:=j) rfl rfl rfl rfl
    have ez := two_levels (free 1) hp et hq ft (a:=z) (b:=k) (c:=x) (d:=x+1) rfl rfl rfl rfl
    obtain rfl : y=j := by omega
    obtain rfl : z=k := by omega
    rfl
  · change y=j at sameAx
    subst j
    have ez := two_levels (free 0) hp hq et ft (a:=y) (b:=y+1) (c:=z) (d:=k) rfl rfl rfl rfl
    have ex := two_levels (free 2) hp et hq ft (a:=x) (b:=i) (c:=y) (d:=y+1) rfl rfl rfl rfl
    obtain rfl : z=k := by omega
    obtain rfl : x=i := by omega
    rfl
  · change z=k at sameAx
    subst k
    have ex := two_levels (free 1) hp hq et ft (a:=z) (b:=z+1) (c:=x) (d:=i) rfl rfl rfl rfl
    have ey := two_levels (free 0) hp et hq ft (a:=y) (b:=j) (c:=z) (d:=z+1) rfl rfl rfl rfl
    obtain rfl : x=i := by omega
    obtain rfl : y=j := by omega
    rfl

theorem injective {s : Finset Point} (g : Grow s)
    (eqn : CubicSupport131.per s+6=4*layersTotal s) :
    Set.InjOn index (internal s : Set Edge) :=
  fun _ he _ hf cut => unique_edges (fun d => no_rectangle (planar g d) (tight_planes g eqn d)) he hf cut

theorem span_total {s : Finset Point} (g : Grow s) :
    layersTotal s = Place131.span s (inhabited g) Place131.X+
      Place131.span s (inhabited g) Place131.Y+Place131.span s (inhabited g) Place131.Z := by
  rw [layersTotal,layer_card s g 0,layer_card s g 1,layer_card s g 2]
  rfl

theorem injective_span {s : Finset Point} (g : Grow s)
    (eqn : CubicSupport131.per s+6 = 4*(Place131.span s (inhabited g) Place131.X+
      Place131.span s (inhabited g) Place131.Y+Place131.span s (inhabited g) Place131.Z)) :
    Set.InjOn index (internal s : Set Edge) := injective g (by rwa [span_total g])

#print axioms injective_span

end MinimalProjection131
