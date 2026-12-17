import Cubic220
set_option autoImplicit false
namespace Lattice220
open Finset
open AdjacentStars135 (Site)

theorem alternate (U : Finset Site) (w p : Site) (h : w∈shared U) :
    ∃q∈U,q≠p∧w∈neighbours U q := by
  obtain ⟨r,m,i⟩ := mem_biUnion.mp h
  obtain ⟨a,b⟩ := mem_filter.mp i
  by_cases j : r=p
  · subst r;exact b
  · exact ⟨r,m,j,a⟩

theorem belongsShared (U : Finset Site) (p q w : Site) (u : p∈U) (v : q∈U)
    (j : p≠q) (a : w∈neighbours U p) (b : w∈neighbours U q) : w∈shared U :=
  mem_biUnion.mpr ⟨p,u,mem_filter.mpr ⟨a,q,v,Ne.symm j,b⟩⟩

theorem sharedBy (U J : Finset Site) (p : Site) (h : turn U p J) (g : J⊆directions) :
    neighbours U p∩shared U ⊆ J.image (fun a=>p+a) := by
  intro w hw
  obtain ⟨f,l⟩ := mem_inter.mp hw
  obtain ⟨q,hq,nq,b⟩ := alternate U w p l
  obtain ⟨a,e,rfl⟩ := mem_image.mp f
  obtain ⟨r,s,t⟩ := mem_image.mp b
  obtain ⟨pa,ea⟩ := mem_sdiff.mp e
  have pr := reversed r (mem_sdiff.mp s).1
  have v : p+(a+ -r)=q := by rw [←add_assoc,←t,add_neg_cancel_right]
  have j : a+ -r≠0 := by intro z;rw [z,add_zero] at v;exact nq v.symm
  obtain ⟨c,hc,d,hd,eq⟩ := h a pa (-r) pr j (by rw [v]; exact hq)
  have cd : c∈directions := (mem_filter.mp hc).1
  have dd : d∈directions := by
    rcases mem_union.mp hd with i|i
    · exact (mem_filter.mp i).1
    · exact g i
  rcases twoSteps a pa (-r) pr c cd d dd eq j with x|x
  · exact (ea (x.symm ▸ hc)).elim
  · subst d
    exact mem_image.mpr ⟨a,(mem_union.mp hd).resolve_left ea,rfl⟩

theorem conditionAll (U : Finset Site) (J : Site→Finset Site)
    (t : ∀p∈U,turn U p (J p)) (s : ∀p∈U,J p⊆directions)
    (d : ∀p∈U,(ports U p).card=2 ∨ (ports U p).card=4)
    (k : ∀p∈U,2*(J p).card+(ports U p).card≤6) :
    ∃B:Finset Site,∀p∈U,(∑w∈neighbours U p,(if w∈B then (1:ℝ) else -1))=0 := by
  let N := fun p:U=>neighbours U p.val
  let r := fun p:U=>(N p).card/2
  have a : ∀p,(N p).card=2*r p := by
    intro p
    have e := cardOutside U p
    have b := d p p.property
    dsimp only [N,r]
    omega
  have m : ∀p,(N p∩shared U).card≤r p := by
    intro p
    have w := card_le_card (sharedBy U _ p (t p p.property) (s p p.property))
    have y := le_trans w card_image_le
    have z := k p p.property
    have v := cardOutside U p
    dsimp only [N,r]
    omega
  obtain ⟨B,b⟩ := balanced N (shared U) r a m
    (fun p q w z=>belongsShared U p q w p.property q.property (fun u=>z (Subtype.ext u)))
  exact ⟨B,fun p hp=>exterior _ _ _ (a ⟨p,hp⟩) (b ⟨p,hp⟩)⟩

#print axioms alternate
#print axioms belongsShared
#print axioms sharedBy
#print axioms conditionAll
end Lattice220
