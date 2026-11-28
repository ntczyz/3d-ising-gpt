import AnimalSize131
import Orbit131

namespace Catalogue131
open Sparse57 (Point)
open Place131 CubicSupport131 Linked131
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

def window (k : Nat) : Finset Point :=
  let axis := Finset.Icc (0:ℤ) ((k:ℤ)+6)
  axis ×ˢ (axis ×ˢ axis)

def admissible (k : Nat) (s : Finset Point) : Prop :=
  ∃ h : s.Nonempty, corner s h=0 ∧ 4*(span s h X+span s h Y+span s h Z)≤k+6

def catalog (k : Nat) : Finset (Finset Point) := by
  classical
  exact (window k).powerset.filter (admissible k)

theorem in_window (k : Nat) {s : Finset Point} (h : admissible k s) : s⊆window k := by
  obtain ⟨ne,atZero,cutoff⟩ := h
  have x0 : lo s ne X=0 := congrArg X atZero
  have y0 : lo s ne Y=0 := congrArg Y atZero
  have z0 : lo s ne Z=0 := congrArg Z atZero
  intro p hp
  have interval (f : Point → ℤ) (low : lo s ne f=0) (lim : span s ne f≤k+6) :
      0≤f p ∧ f p≤(k:ℤ)+6 := by
    have l := below hp f
    have u := above hp f
    rw [span,low] at lim
    have cast_l := Int.toNat_of_nonneg (show 0≤hi s ne f-0+1 by omega)
    omega
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (interval X x0 (by omega)),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (interval Y y0 (by omega)),
      Finset.mem_Icc.mpr (interval Z z0 (by omega))⟩⟩

theorem mem_catalog {s : Finset Point} {k : Nat} : s∈catalog k ↔ admissible k s := by
  classical
  simp only [catalog,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨in_window k h,h⟩⟩

def places (a b c : Nat) (s : Finset Point) :=
  if h : s.Nonempty then positions a b c s h else ∅

theorem place_iff (a b c : Nat) (s : Finset Point) (h : s.Nonempty) (o : Point) :
    o∈places a b c s ↔ shift o s⊆brick a b c := by
  simp only [places,dif_pos h,position_iff]

theorem weight_empty (k : Nat) : weight k ∅=0 := by
  have eqn := energy_coefficient (t:=(∅ : Finset Point)) Finset.Subset.rfl k
  simpa [F,energyNum,(ground ∅).mpr rfl,weight] using eqn.symm

theorem shape_in_catalog {k : Nat} (s : Finset Point) (h : s.Nonempty) (nz : weight k s≠0) :
    shape s h∈catalog k := by
  let t := shape s h
  have ht : t.Nonempty := nonempty_shift h _
  have wt : weight k t=weight k s := Orbit131.weight_shift _ _ _
  exact mem_catalog.mpr ⟨ht,shape_zero _ _,AnimalSize131.span_cutoff ht Finset.Subset.rfl k
    (by change weight k t≠0; rwa [wt])⟩

def copies (k a b c : Nat) := (catalog k).sigma (fun s => places a b c s)

def embed (pair : (Σ _ : Finset Point, Point)) := shift pair.2 pair.1

theorem corners (k a b c : Nat) {p : (Σ _ : Finset Point, Point)} (hp : p∈copies k a b c) :
    ∃ h : (embed p).Nonempty, corner (embed p) h=p.2 := by
  have h := (Finset.mem_sigma.mp hp).1
  obtain ⟨ne,z,_⟩ := mem_catalog.mp h
  exact ⟨nonempty_shift ne _, (corner_shift _ _ ne).trans (by rw [z,add_zero])⟩

theorem unique_copy (k a b c : Nat) {p q : (Σ _ : Finset Point, Point)} (hp : p∈copies k a b c)
    (hq : q∈copies k a b c) (eqn : embed p=embed q) : p=q := by
  obtain ⟨ne,pc⟩ := corners k a b c hp
  obtain ⟨me,qc⟩ := corners k a b c hq
  have eqo : p.2=q.2 := pc.symm.trans ((by congr 1 : corner (embed p) ne=corner (embed q) me).trans qc)
  obtain ⟨s,o⟩ := p
  obtain ⟨t,v⟩ := q
  change o=v at eqo
  subst v
  have st := congrArg (shift (-o)) eqn
  simp only [embed,shift_shift,neg_add_self,shift_zero] at st
  cases st
  rfl

theorem inside_copy (k a b c : Nat) {pair : (Σ _ : Finset Point, Point)} (h : pair∈copies k a b c) :
    embed pair⊆brick a b c :=
  (place_iff a b c pair.1 (mem_catalog.mp (Finset.mem_sigma.mp h).1).choose pair.2).mp
    (Finset.mem_sigma.mp h).2

theorem coverage (k a b c : Nat) (s : Finset Point) (sub : s⊆brick a b c) (nz : weight k s≠0) :
    s∈(copies k a b c).image embed := by
  have ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,weight_empty] at nz
    exact nz rfl
  let t := shape s ne
  let o := corner s ne
  have put : shift o t=s := recover _ _
  have matchPos := (place_iff a b c t (nonempty_shift ne _) o).mpr (put ▸ sub)
  exact Finset.mem_image.mpr ⟨⟨t,o⟩, Finset.mem_sigma.mpr ⟨shape_in_catalog _ ne nz,matchPos⟩,put⟩

theorem finite_formula (k a b c : Nat) :
    PowerSeries.coeff ℝ k (F per (brick a b c)) =
      ∑ s∈catalog k, ((places a b c s).card:ℝ)*weight k s := by
  classical
  let pairs := copies k a b c
  let cover := pairs.image embed
  have sub : cover⊆(brick a b c).powerset := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_powerset.mpr (inside_copy k a b c hp)
  calc
    PowerSeries.coeff ℝ k (F per (brick a b c))
      = ∑ s∈(brick a b c).powerset,weight k s := by
        rw [energy_coefficient (Finset.Subset.rfl (s:=brick a b c)) k]
        exact Finset.sum_congr rfl (fun s hs => Orbit131.ambient_weight (Finset.mem_powerset.mp hs) k)
    _ = ∑ s∈cover,weight k s := by
      symm
      exact Finset.sum_subset sub (fun s hs h => by
        by_contra nz
        exact h (coverage k a b c _ (Finset.mem_powerset.mp hs) nz))
    _ = ∑ p∈pairs,weight k (embed p) :=
      Finset.sum_image (fun _ hp _ hq => unique_copy k a b c hp hq)
    _ = ∑ s∈catalog k,∑ o∈places a b c s,weight k (shift o s) :=
      Finset.sum_sigma _ _ _
    _ = ∑ s∈catalog k,((places a b c s).card:ℝ)*weight k s := by
      simp only [show ∀ o s,weight k (shift o s)=weight k s from fun o s => Orbit131.weight_shift o s k,
        Finset.sum_const,nsmul_eq_mul]

end
end Catalogue131
