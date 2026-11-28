import WallBox131
import Mathlib.Data.Finset.Preimage

namespace ExactRadius131
open RectGas130 RectMono130 WallGas130 WallLocal131 WallBox131 JetDisk130
open scoped BigOperators
noncomputable section

theorem rename_Z {B : Type} [DecidableEq B] (G H : Grid B) (e : B ↪ B) (s : Finset B)
    (agrees : ∀ d⊆s,G.Closed d ↔ H.Closed (d.map e)) :
    G.Z weights s=H.Z weights (s.map e) := by
  let f : G.Config s → H.Config (s.map e) := fun d =>
    ⟨d.val.map e,Finset.map_subset_map.mpr d.property.1,(agrees _ d.property.1).mp d.property.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b eqn
      exact Subtype.ext (Finset.map_inj.mp (congrArg Subtype.val eqn))
    · intro t
      obtain ⟨u,hu,eqn⟩ := Finset.subset_map_iff.mp t.property.1
      refine ⟨⟨u,hu,(agrees u hu).mpr (eqn ▸ t.property.2)⟩,Subtype.ext eqn.symm⟩
  apply Fintype.sum_equiv (Equiv.ofBijective f bij)
  intro d
  change (∏ i∈d.val,weights i) = ∏ i∈d.val.map e,weights i
  simp [weights]

def width (n : Nat) := 2*n+2
def mid (n : Nat) : C := (n+1,n+1,n+1)
def anchor (n : Nat) := Bond.x (n+1) (n+1) (n+1)
def patch (n : Nat) := (sites (width n) (width n) (width n)).filter (fun e => height (mid n) e≤n)
theorem patch_spec (n : Nat) (e : Bond) :
    e∈patch n ↔ positive (lower e) ∧ strict (width n) (width n) (width n) (lower e) := by
  cases e <;> simp only [patch,Finset.mem_filter,sites_x,sites_y,sites_z,band,mid,width,positive,strict,lower] <;> omega

def fits (n : Nat) (o : C) (X Y Z : Nat) :=
  o.1+width n≤X ∧ o.2.1+width n≤Y ∧ o.2.2+width n≤Z

theorem image_inner {n X Y Z : Nat} {o : C} (room : fits n o X Y Z)
    {a : Bond} (ha : a∈patch n) : strict X Y Z (lower (emb o a)) := by
  have h := ((patch_spec n a).mp ha).2
  rw [lower_map]
  dsimp [strict,add,fits] at *
  omega

theorem in_sites {X Y Z : Nat} {a : Bond} (he : strict X Y Z (lower a)) : a∈sites X Y Z := by
  cases a <;> simp only [sites_x,sites_y,sites_z,strict,lower] at * <;> omega
theorem covers {n : Nat} (o : C) (a : Bond) (ha : height (add o (mid n)) a≤n) :
    a∈(patch n).map (emb o) := by
  rw [band] at ha
  rcases o with ⟨x,y,z⟩
  cases a with
  | x i j k | y i j k | z i j k =>
    dsimp [lower,add,mid] at ha
    first
    | refine Finset.mem_map.mpr ⟨Bond.x (i-x) (j-y) (k-z),?_,?_⟩; rotate_left
      change Bond.x _ _ _=Bond.x _ _ _
    | refine Finset.mem_map.mpr ⟨Bond.y (i-x) (j-y) (k-z),?_,?_⟩; rotate_left
      change Bond.y _ _ _=Bond.y _ _ _
    | refine Finset.mem_map.mpr ⟨Bond.z (i-x) (j-y) (k-z),?_,?_⟩; rotate_left
      change Bond.z _ _ _=Bond.z _ _ _
    · simp only [emb,move,Function.Embedding.coeFn_mk,Bond.x.injEq,Bond.y.injEq,Bond.z.injEq]
      omega
    · rw [patch_spec]; dsimp [positive,strict,width,lower]; omega

theorem translate_Z {n X Y Z : Nat} (o : C) (room : fits n o X Y Z)
    (s : Finset Bond) (hs : s⊆patch n) :
    (grid (width n) (width n) (width n)).Z weights s=(grid X Y Z).Z weights (s.map (emb o)) := by
  apply rename_Z
  intro d hd
  have small := hd.trans hs
  rw [WallBox131.closed_iff (fun x hx => ((patch_spec n x).mp (small hx)).2),
    WallBox131.closed_iff (fun _ hx => by obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hx; exact image_inner room (small he))]
  exact (translate_closed o d (fun x hx => ((patch_spec n x).mp (small hx)).1)).symm

def sample (n : Nat) := c (defectSeries (grid (width n) (width n) (width n)) (patch n) (anchor n)) n

theorem physical {n X Y Z : Nat} (o : C) (room : fits n o X Y Z)
    (u : Finset Bond) (available : (patch n).map (emb o)⊆u) :
    c (defectSeries (grid X Y Z) u (emb o (anchor n))) n=sample n := by
  let h := height (add o (mid n))
  have root : h (emb o (anchor n))=0 := by simp [h,height,gap,mid,anchor,emb,move,lower,add]
  have cut := local_coeff (grid X Y Z) h n u ((patch n).map (emb o)) available
    (fun x _ hx => covers o x hx) (lip X Y Z _ ) _ root n le_rfl
  rw [cut]
  have moveQ := translate_Z o room (patch n) Finset.Subset.rfl
  have moveDel := translate_Z o room ((patch n).erase (anchor n)) (Finset.erase_subset _ _)
  have erase : ((patch n).erase (anchor n)).map (emb o)=((patch n).map (emb o)).erase (emb o (anchor n)) := by
    ext x; simp only [Finset.mem_map,Finset.mem_erase]
    constructor
    · rintro ⟨b,⟨ne,hb⟩,rfl⟩
      exact ⟨fun eqn => ne ((emb o).injective eqn),b,hb,rfl⟩
    · rintro ⟨ne,b,hb,rfl⟩
      exact ⟨b,⟨fun e => ne (congrArg _ e),hb⟩,rfl⟩
  rw [erase] at moveDel
  simp only [sample,defectSeries,moveQ,moveDel]

theorem free_box {n X Y Z : Nat} (o : C) (room : fits n o X Y Z) :
    c (defectSeries (grid X Y Z) (sites X Y Z) (emb o (anchor n))) n=sample n :=
  physical o room _ (fun _ hx => by obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hx; exact in_sites (image_inner room he))

open CubicBranch130
theorem center_row (n l : Nat) (hl : n+1≤l) :
    (LexThermo130.row (boxes l) n:ℝ)=sample n := by
  let o : C := (l-(n+1),l-(n+1),l-(n+1))
  have room : fits n o (dimX l) (dim l) (dim l) := by dsimp [fits,width,o,dimX,dim]; omega
  have same : emb o (anchor n)=mark l := by simp [emb,o,anchor,move,mark]; omega
  have e := free_box o room
  rw [same,IntegerWall130.coefficient_integer] at e
  exact e

theorem infinite_sample (n : Nat) : (CubicBranch130.coeff n:ℝ)=sample n := by
  obtain ⟨l,hl⟩ := CubicBranch130.stable n
  let L := max l (n+1)
  rw [←hl L (le_max_left _ _)]
  exact center_row n L (le_max_right _ _)

theorem exact_row (n l : Nat) (hl : n+1≤l) :
    CubicBranch130.coeff n=LexThermo130.row (boxes l) n :=
  Int.cast_injective ((infinite_sample n).trans (center_row n l hl).symm)
end
end ExactRadius131
