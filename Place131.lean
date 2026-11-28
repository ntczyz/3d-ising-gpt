import PhysicalSupport131

namespace Place131
open Sparse57 (Point)
open PhysicalSupport131 (region region_spec)
open scoped BigOperators
noncomputable section

def lo (s : Finset Point) (hs : s.Nonempty) (f : Point → ℤ) := (s.image f).min' (hs.image f)
def hi (s : Finset Point) (hs : s.Nonempty) (f : Point → ℤ) := (s.image f).max' (hs.image f)
def span (s : Finset Point) (hs : s.Nonempty) (f : Point → ℤ) :=
  (hi s hs f-lo s hs f+1).toNat
def shift (o : Point) (s : Finset Point) := s.image (fun p => o+p)
def X (p : Point) := p.1
def Y (p : Point) := p.2.1
def Z (p : Point) := p.2.2
def corner (s : Finset Point) (hs : s.Nonempty) : Point := (lo s hs X,lo s hs Y,lo s hs Z)
def shape (s : Finset Point) (hs : s.Nonempty) := shift (-(corner s hs)) s
theorem below {s : Finset Point} {p : Point} (hp : p∈s) (f : Point → ℤ) :
    lo s ⟨p,hp⟩ f≤f p := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
theorem above {s : Finset Point} {p : Point} (hp : p∈s) (f : Point → ℤ) :
    f p≤hi s ⟨p,hp⟩ f := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
theorem lo_hit (s : Finset Point) (h : s.Nonempty) (f : Point → ℤ) :
    ∃ p∈s,f p=lo s h f := Finset.mem_image.mp (Finset.min'_mem _ _)
theorem hi_hit (s : Finset Point) (h : s.Nonempty) (f : Point → ℤ) :
    ∃ p∈s,f p=hi s h f := Finset.mem_image.mp (Finset.max'_mem _ _)
theorem nonempty_shift {s : Finset Point} (h : s.Nonempty) (o : Point) : (shift o s).Nonempty :=
  h.image _
theorem shift_shift (g o : Point) (s : Finset Point) : shift g (shift o s)=shift (g+o) s := by
  simp only [shift,Finset.image_image,add_assoc,Function.comp_def]
@[simp] theorem shift_zero (s : Finset Point) : shift 0 s=s := by simp [shift]

theorem affine_lo (o : Point) (s : Finset Point) (hs : s.Nonempty) (f : Point → ℤ)
    (hom : ∀ p : Point,f (o+p)=f o+f p) :
    lo (shift o s) (nonempty_shift hs o) f=f o+lo s hs f := by
  apply le_antisymm
  · obtain ⟨p,hp,e⟩ := lo_hit s hs f
    rw [←e,←hom]; exact below (Finset.mem_image_of_mem _ hp) _
  · obtain ⟨q,hq,e⟩ := lo_hit (shift o s) (nonempty_shift hs o) f
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [←e,hom]; exact add_le_add_left (below hp _) _
theorem corner_shift (o : Point) (s : Finset Point) (hs : s.Nonempty) :
    corner (shift o s) (nonempty_shift hs o)=o+corner s hs := by
  simp only [corner,affine_lo o s hs X (fun _ => rfl),affine_lo o s hs Y (fun _ => rfl),
    affine_lo o s hs Z (fun _ => rfl)]
  rfl
theorem shape_zero (s : Finset Point) (hs : s.Nonempty) :
    corner (shape s hs) (nonempty_shift hs _)=0 := by
  exact (corner_shift _ s hs).trans (neg_add_self _)
theorem recover (s : Finset Point) (hs : s.Nonempty) : shift (corner s hs) (shape s hs)=s := by
  rw [shape,shift_shift,add_neg_self,shift_zero]

def positions (a b c : Nat) (s : Finset Point) (h : s.Nonempty) : Finset Point :=
  Finset.Ioo (-lo s h X) ((a:ℤ)+1-hi s h X) ×ˢ
    (Finset.Ioo (-lo s h Y) ((b:ℤ)+1-hi s h Y) ×ˢ Finset.Ioo (-lo s h Z) ((c:ℤ)+1-hi s h Z))
def brick (a b c : Nat) := region (a+1) (b+1) (c+1)

theorem fits_axis (s : Finset Point) (hs : s.Nonempty) (f : Point → ℤ) (t : ℤ) (a : Nat) :
    (-lo s hs f<t ∧ t<(a:ℤ)+1-hi s hs f) ↔ ∀ p∈s,0<t+f p ∧ t+f p<(a:ℤ)+1 := by
  constructor
  · intro h p hp
    have l := below hp f
    have u := above hp f
    omega
  · intro h
    obtain ⟨p,hp,e⟩ := lo_hit s hs f
    obtain ⟨q,hq,g⟩ := hi_hit s hs f
    have a := (h p hp).1
    have b := (h q hq).2
    omega

theorem position_iff (a b c : Nat) (s : Finset Point) (hs : s.Nonempty) (o : Point) :
    o∈positions a b c s hs ↔ shift o s⊆brick a b c := by
  simp only [positions,Finset.mem_product,Finset.mem_Ioo,fits_axis]
  constructor
  · rintro ⟨hx,hy,hz⟩ p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    apply (region_spec _ _ _ _ _ _).2
    simpa [X,Y,Z] using And.intro (hx q hq) (And.intro (hy q hq) (hz q hq))
  · intro sub
    have pt (q : Point) (hq : q∈s) := (region_spec _ _ _ _ _ _).1 (sub (Finset.mem_image_of_mem _ hq))
    exact ⟨fun q hq => by simpa [X] using (pt q hq).1,
      fun q hq => by simpa [Y] using (pt q hq).2.1,fun q hq => by simpa [Z] using (pt q hq).2.2⟩

theorem count (a b c : Nat) (s : Finset Point) (hs : s.Nonempty) :
    (positions a b c s hs).card =
    (a+1-span s hs X)*(b+1-span s hs Y)*(c+1-span s hs Z) := by
  have axis (f : Point → ℤ) (n : Nat) :
      (Finset.Ioo (-lo s hs f) ((n:ℤ)+1-hi s hs f)).card=n+1-span s hs f := by
    let p := hs.choose
    have hp : p∈s := hs.choose_spec
    have h := (below hp f).trans (above hp f)
    rw [Int.card_Ioo]; unfold span
    have s' := Int.toNat_of_nonneg (show 0≤hi s hs f-lo s hs f+1 by omega)
    by_cases t : 0≤(n:ℤ)+1-hi s hs f- -lo s hs f-1
    · have z := Int.toNat_of_nonneg t; omega
    · rw [Int.toNat_eq_zero.mpr (by omega)]; omega
  simp [positions,Finset.card_product,axis,Nat.mul_assoc]
end
end Place131
