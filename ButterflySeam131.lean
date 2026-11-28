import CubicSupport131
namespace ButterflySeam131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131

theorem contact {a b : Finset Point} (h : Disjoint a b) (e : Edge) :
    e∈boundary a∩boundary b ↔ (e.1∈a ∧ tip e∈b) ∨ (e.1∈b ∧ tip e∈a) := by
  have x : e.1∈a → e.1∉b := fun ha => Finset.disjoint_left.mp h ha
  have y : tip e∈a → tip e∉b := fun ha => Finset.disjoint_left.mp h ha
  simp only [Finset.mem_inter,mem_boundary]
  tauto

theorem glue {a b : Finset Point} (h : Disjoint a b) :
    per (a∪b)+2*(boundary a∩boundary b).card=per a+per b := by
  have eqn : boundary (a∪b)=(boundary a∪boundary b)\(boundary a∩boundary b) := by
    ext e
    have x : e.1∈a → e.1∉b := fun ha => Finset.disjoint_left.mp h ha
    have y : tip e∈a → tip e∉b := fun ha => Finset.disjoint_left.mp h ha
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,mem_boundary,Finset.mem_union]
    tauto
  have sub : boundary a∩boundary b⊆boundary a∪boundary b :=
    (Finset.inter_subset_left _ _).trans (Finset.subset_union_left _ _)
  have decomp := Finset.card_sdiff_add_card_eq_card sub
  have both := Finset.card_union_add_card_inter (boundary a) (boundary b)
  unfold per
  rw [eqn]
  omega

abbrev Site := ℤ × ℤ
def atX (x : ℤ) : Site ↪ Point where
  toFun q := (x,q)
  inj' := fun _ _ h => Prod.mk.inj h |>.2
def edgeX (x : ℤ) : Site ↪ Edge where
  toFun q := ((x,q),0)
  inj' := fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2
def plane (x : ℤ) (s : Finset Site) := s.map (atX x)
def common (x : ℤ) (a : Finset Point) (s : Finset Site) := s.filter fun q => (x,q)∈a

theorem in_plane (u x : ℤ) (q : Site) (s : Finset Site) :
    (u,q)∈plane x s ↔ u=x ∧ q∈s := by
  simp [plane,atX,eq_comm]
  exact and_comm

theorem in_edges (u x : ℤ) (q : Site) (d : Fin 3) (s : Finset Site) :
    ((u,q),d)∈s.map (edgeX x) ↔ u=x ∧ q∈s ∧ d=0 := by
  simp [edgeX,eq_comm,and_assoc,and_comm,and_left_comm]

theorem planes_disjoint {x : ℤ} {a : Finset Point} (left : ∀ p∈a,p.1≤x) (s : Finset Site) :
    Disjoint a (plane (x+1) s) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨u,q⟩ ha hb
  have le := left _ ha
  have eqn := (in_plane _ _ _ _).mp hb
  dsimp only at le; omega

theorem interface {x : ℤ} {a : Finset Point} (left : ∀ p∈a,p.1≤x) (s : Finset Site) :
   boundary a ∩ boundary (plane (x+1) s)=(common x a s).map (edgeX x) := by
  ext e
  obtain ⟨⟨u,y,z⟩,d⟩ := e
  rw [contact (planes_disjoint left s),in_edges]
  have cap (v : ℤ) (q : Site) (hh : x<v) : (v,q)∉a := by
    intro hv; exact (not_le_of_gt hh) (left _ hv)
  fin_cases d <;> simp [tip,in_plane,common]
  · constructor
    · rintro (⟨ha,hx,hs⟩|⟨⟨hx,_⟩,ha⟩)
      · have ux : u=x := by omega
        subst u; exact ⟨rfl,hs,ha⟩
      · have bad := cap (u+1) (y,z) (by omega)
        exact False.elim (bad ha)
    · rintro ⟨rfl,hs,ha⟩
      exact Or.inl ⟨ha,by omega,hs⟩
  · constructor
    · intro ha hx _; exact cap u _ (by omega) ha
    · intro hx _; exact cap u _ (by omega)
  · constructor
    · intro ha hx _; exact cap u _ (by omega) ha
    · intro hx _; exact cap u _ (by omega)

theorem add_slice {x : ℤ} {a : Finset Point} (left : ∀ p∈a,p.1≤x) (s : Finset Site) :
    per (a∪plane (x+1) s)+2*(common x a s).card=per a+per (plane (x+1) s) := by
  simpa only [interface left s,Finset.card_map] using glue (planes_disjoint left s)

def sides (x : ℤ) (s : Finset Site) := (boundary (plane x s)).filter fun e => e.2≠0
theorem split_caps (x : ℤ) (s : Finset Site) :
    boundary (plane x s)= (s.map (edgeX (x-1)) ∪ s.map (edgeX x)) ∪ sides x s := by
  ext e
  obtain ⟨⟨u,y,z⟩,d⟩ := e
  simp only [Finset.mem_union,in_edges,sides,Finset.mem_filter,mem_boundary]
  fin_cases d <;> simp [tip,in_plane]
  by_cases inside : (y,z)∈s <;> simp [inside]
  omega

theorem plane_cost (x : ℤ) (s : Finset Site) :
    per (plane x s)=2*s.card+(sides x s).card := by
  have caps : Disjoint (s.map (edgeX (x-1))) (s.map (edgeX x)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨⟨u,q⟩,d⟩ l r
    rw [in_edges] at l r; omega
  have rim : Disjoint (s.map (edgeX (x-1)) ∪ s.map (edgeX x)) (sides x s) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨⟨u,q⟩,d⟩ l r
    simp only [Finset.mem_union,in_edges] at l
    have nz : d≠0 := (Finset.mem_filter.mp r).2
    tauto
  rw [per,split_caps,Finset.card_union_of_disjoint rim,Finset.card_union_of_disjoint caps]
  simp; omega

def top (x : ℤ) (a : Finset Point) := (a.filter (fun p => p.1=x)).image Prod.snd
theorem in_top (x : ℤ) (a : Finset Point) (q : Site) : q∈top x a ↔ (x,q)∈a := by
  rcases q with ⟨y,z⟩
  constructor
  · rintro h
    obtain ⟨⟨u,t⟩,hu,ht⟩ := Finset.mem_image.mp h
    obtain ⟨ha,(rfl : u=x)⟩ := Finset.mem_filter.mp hu
    change t=(y,z) at ht
    exact ht ▸ ha
  · intro h
    exact Finset.mem_image.mpr ⟨(x,y,z),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

def mismatch (p q : Finset Site) := (p∪q)\(p∩q)
theorem hamming_card (p q : Finset Site) :
    (mismatch p q).card+2*(p∩q).card=p.card+q.card := by
  have sub : p∩q⊆p∪q := (Finset.inter_subset_left _ _).trans (Finset.subset_union_left _ _)
  have d := Finset.card_sdiff_add_card_eq_card sub
  have b := Finset.card_union_add_card_inter p q
  unfold mismatch; omega

-- The physical three-dimensional boundary update in Hamming-transfer form.
theorem perimeter_transfer {x : ℤ} {a : Finset Point} (left : ∀ p∈a,p.1≤x) (s : Finset Site) :
    per (a∪plane (x+1) s)+(top x a).card =
      per a+(sides (x+1) s).card+s.card+(mismatch (top x a) s).card := by
  have cut := add_slice left s
  rw [plane_cost] at cut
  have ov : common x a s=top x a∩s := by ext q; simp [common,in_top,and_comm]
  rw [ov] at cut
  have join := hamming_card (top x a) s
  omega

end ButterflySeam131
