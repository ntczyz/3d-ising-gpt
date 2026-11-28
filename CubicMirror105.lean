import Mirror105
namespace CubicMirror105
open Sparse57 (Point)
open Incident102 (Edge tip sign)
open CoreBox105 (induced induced_spec)
open BigOperators

def reflect (v : Point) : Point := (-v.1,v.2)
def bond (e : Edge) : Edge := (((if e.2=0 then -e.1.1-1 else -e.1.1),e.1.2),e.2)
@[simp] theorem reflect_twice (v : Point) : reflect (reflect v)=v := by simp [reflect]
@[simp] theorem bond_twice (e : Edge) : bond (bond e)=e := by
  rcases e with ⟨⟨x,y,z⟩,i⟩; fin_cases i <;> simp [bond]
theorem bond_inj : Function.Injective bond := fun _ _ h => by simpa using congrArg bond h

theorem endpoints (e : Edge) : (bond e).1=(if e.2=0 then reflect (tip e) else reflect e.1) ∧
    tip (bond e)=(if e.2=0 then reflect e.1 else reflect (tip e)) := by
  rcases e with ⟨⟨x,y,z⟩,i⟩; fin_cases i <;> simp [bond,reflect,tip]
  omega

def symmetric (D : Finset Point) := D∪D.image reflect
theorem contains (D : Finset Point) : D⊆symmetric D := Finset.subset_union_left _ _
theorem invariant (D : Finset Point) (v : Point) : reflect v∈symmetric D ↔ v∈symmetric D := by
  have e (p q : Point) : reflect p=q ↔ p=reflect q := ⟨fun h => by rw [←h,reflect_twice],fun h => by rw [h,reflect_twice]⟩
  simp [symmetric,Finset.mem_image,e,or_comm]
theorem invariant_bond (D : Finset Point) (e : Edge) : bond e ∈induced (symmetric D) ↔ e∈induced (symmetric D) := by
  rw [induced_spec,induced_spec,(endpoints e).1,(endpoints e).2]
  split_ifs <;> simp [invariant,and_comm]

def side (e : Edge) : ℤ := e.1.1+(tip e).1
theorem side_flip (e : Edge) : side (bond e)= -side e := by
  rcases e with ⟨⟨x,y,z⟩,i⟩; fin_cases i <;> simp [side,tip,bond]
  omega

theorem right_sites (e : Edge) (h : 0<side e) : 0≤e.1.1 ∧ 0≤(tip e).1 := by
  rcases e with ⟨⟨x,y,z⟩,i⟩; fin_cases i <;> simp [side,tip] at * <;> omega
theorem wall_sites (e : Edge) (h : side e=0) : e.1.1=0 ∧ (tip e).1=0 := by
  rcases e with ⟨⟨x,y,z⟩,i⟩; fin_cases i <;> simp [side,tip] at * <;> omega

def half (D : Finset Point) := (induced (symmetric D)).filter (fun e => 0<side e)
def wall (D : Finset Point) := (induced (symmetric D)).filter (fun e => side e=0)
theorem left_iff (D : Finset Point) (e : Edge) : e ∈ (half D).image bond ↔ e∈induced (symmetric D) ∧ side e<0 := by
  constructor
  · rintro he; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hv
    exact ⟨(invariant_bond D v).2 hm,by rw [side_flip]; linarith⟩
  · rintro ⟨he,hs⟩
    exact Finset.mem_image.mpr ⟨bond e,Finset.mem_filter.mpr ⟨(invariant_bond D e).2 he,by simpa [side_flip]⟩,bond_twice e⟩

theorem partition (D : Finset Point) :
    induced (symmetric D)=(half D∪(half D).image bond)∪wall D := by
  ext e
  simp only [Finset.mem_union,left_iff]
  simp only [half,wall,Finset.mem_filter]
  by_cases hm : e∈induced (symmetric D) <;> simp [hm]
  omega

def pair (σ : Point → Bool) (e : Edge) := sign (σ e.1)*sign (σ (tip e))
theorem reflected (σ : Point → Bool) (e : Edge) : pair σ (bond e)=pair (σ ∘ reflect) e := by
  simp only [pair,(endpoints e).1,(endpoints e).2,Function.comp_apply]
  split_ifs <;> simp [mul_comm]

theorem energy_split (D : Finset Point) (σ : Point → Bool) :
    (∑ e∈induced (symmetric D),pair σ e)=
      (∑ e∈half D,pair σ e)+(∑ e∈half D,pair (σ ∘ reflect) e)+(∑ e∈wall D,pair σ e) := by
  have h₁ : Disjoint (half D) ((half D).image bond) := by
    apply Finset.disjoint_left.mpr
    intro e h l
    exact (not_lt_of_ge (Finset.mem_filter.mp h).2.le) ((left_iff _ _).1 l).2
  have h₂ : Disjoint (half D ∪ (half D).image bond) (wall D) := by
    apply Finset.disjoint_left.mpr
    intro e h w
    have hw := (Finset.mem_filter.mp w).2
    rcases Finset.mem_union.mp h with h|h
    · exact (Finset.mem_filter.mp h).2.ne' hw
    · exact ((left_iff _ _).1 h).2.ne hw
  rw [partition,Finset.sum_union h₂,Finset.sum_union h₁,Finset.sum_image (fun _ _ _ _ h => bond_inj h)]
  simp only [reflected]

abbrev Site (D : Finset Point) := ↥(symmetric D)
abbrev Boundary (D : Finset Point) := {v : Site D // v.val.1=0}
abbrev Interior (D : Finset Point) := {v : Site D // 0<v.val.1}

def mirrorSite {D : Finset Point} (v : Site D) : Site D := ⟨reflect v.val,(invariant _ _).2 v.property⟩

@[simp] theorem mirrorSite_twice {D : Finset Point} (v : Site D) : mirrorSite (mirrorSite v)=v :=
  Subtype.ext (reflect_twice _)
theorem fixed {D : Finset Point} (v : Boundary D) : mirrorSite v.val=v.val := by
  apply Subtype.ext
  apply Prod.ext
  · simp [mirrorSite,reflect,v.property]
  · rfl

def address (D : Finset Point) (v : Site D) : Mirror105.V (Boundary D) (Interior D) :=
  if h : v.val.1=0 then Sum.inl ⟨v,h⟩ else
  if p : 0<v.val.1 then Sum.inr (Sum.inl ⟨v,p⟩) else
    Sum.inr (Sum.inr ⟨mirrorSite v,show 0< -v.val.1 by omega⟩)

def locate (D : Finset Point) : Mirror105.V (Boundary D) (Interior D) → Site D :=
  Sum.elim Subtype.val (Sum.elim Subtype.val (fun v => mirrorSite v.val))

def coords (D : Finset Point) : Site D ≃ Mirror105.V (Boundary D) (Interior D) where
  toFun := address D
  invFun := locate D
  left_inv v := by
    unfold address
    split_ifs <;> simp [locate]
  right_inv a := by
    rcases a with v|(v|v)
    · simp [locate,address,v.property]
    · simp [locate,address,v.property,v.property.ne']
    · have h : (mirrorSite v.val).val.1 ≠ 0 := neg_ne_zero.mpr v.property.ne'
      have m : ¬0<(mirrorSite v.val).val.1 := not_lt.mpr (neg_nonpos.mpr v.property.le)
      simp [locate,address,h,m]

theorem right_is_mirror (D : Finset Point) (v : Boundary D ⊕ Interior D) :
    locate D (Mirror105.right v)=mirrorSite (locate D (Mirror105.left v)) := by
  rcases v with v|v
  · exact (fixed v).symm
  · rfl

end CubicMirror105



