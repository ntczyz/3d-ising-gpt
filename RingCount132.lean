import CycleSector132
import CycleCut132

namespace RingCount132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CycleLattice132 (Ring carrier)
open CycleSector132 (IsRing)
open Place131 (corner shift shape)
noncomputable section

abbrev Letter := Bool × Fin 3
abbrev Word (n : ℕ) := Fin n → Letter

def delta (j : Letter) : Point :=
  if j.1 then tip (0,j.2) else -tip (0,j.2)

def position (w : Word n) : Fin (n+1) → Point :=
  Fin.induction (motive:=fun _ => Point) 0 (fun i p => p+delta (w i))

def visited (w : Word n) := Finset.univ.image (position w)

theorem visited_live (w : Word n) : (visited w).Nonempty :=
  ⟨position w 0,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def decoded (w : Word n) := shape (visited w) (visited_live w)

theorem direction {p q : Point} (e : Edge)
    (h : (e.1=p ∧ tip e=q) ∨ (e.1=q ∧ tip e=p)) :
    ∃ j : Letter,q=p+delta j := by
  have identity : tip e=e.1+tip (0,e.2) := by
    simpa only [Orbit131.edgeShift,add_zero] using Orbit131.tip_shift e.1 (0,e.2)
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨(true,e.2),by simpa [delta,h1,h2] using identity⟩
  · refine ⟨(false,e.2),?_⟩
    rw [h1,h2] at identity
    simp [delta,identity]

theorem word_exists (C : CycleLattice132.Ring n) :
    ∃ w : Word n, ∀ i, C.site i=C.site 0+position w i := by
  have each (i : Fin n) : ∃ j : Letter,C.site i.succ=C.site i.castSucc+delta j := by
    apply direction (C.bond i.castSucc)
    simpa only [CycleCut132.advance] using C.ends i.castSucc
  choose w hw using each
  refine ⟨w,?_⟩
  apply Fin.induction
  · simp [position]
  · intro i ih
    rw [hw i,ih]
    simp [position,add_assoc]

theorem shape_of_positions (C : CycleLattice132.Ring n) (live : (carrier C).Nonempty)
    (w : Word n) (hw : ∀ i,C.site i=C.site 0+position w i) : decoded w=shape (carrier C) live := by
  have eqn : carrier C=shift (C.site 0) (visited w) := by
    rw [carrier,visited,shift,Finset.image_image]
    apply Finset.image_congr
    intro i _
    exact hw i
  have invariant (o : Point) (s : Finset Point) (ne : s.Nonempty) :
      shape (shift o s) (Place131.nonempty_shift ne o)=shape s ne := by
    unfold shape
    rw [Place131.corner_shift,Place131.shift_shift]
    congr 1
    abel
  simpa only [eqn,decoded] using (invariant (C.site 0) (visited w) (visited_live w)).symm

theorem normalized_exists (C : CycleLattice132.Ring n) (live : (carrier C).Nonempty) :
    ∃ w : Word n,decoded w=shape (carrier C) live := by
  obtain ⟨w,hw⟩ := word_exists C
  exact ⟨w,shape_of_positions C live w hw⟩

def candidates (n : ℕ) := (Finset.univ : Finset (Word n)).image decoded

theorem candidates_bound (n : ℕ) : (candidates n).card≤6^n := by
  apply (Finset.card_image_le : (candidates n).card≤(Finset.univ : Finset (Word n)).card).trans
  simp [Fintype.card_fun,Fintype.card_prod,Letter]

def rings : ℕ → Finset (Finset Point)
  | 0 => ∅
  | n+1 => by classical exact (candidates n).filter (fun s => IsRing s ∧ s.card=n+1)

theorem count (N : ℕ) : (rings N).card≤6^(N-1) := by
  classical
  cases N with
  | zero => simp [rings]
  | succ n => exact (Finset.card_filter_le _ _).trans (by simpa using candidates_bound n)

theorem count_le (N : ℕ) : (rings N).card≤6^N :=
  (count N).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem rings_iff {N : ℕ} {s : Finset Point} :
    s∈rings N ↔ IsRing s ∧ s.card=N ∧ ∃ h:s.Nonempty,corner s h=0 := by
  classical
  cases N with
  | zero =>
    simp only [rings,Finset.not_mem_empty,false_iff]
    rintro ⟨_,empty,h,_⟩
    exact (Nat.ne_of_gt (Finset.card_pos.mpr h)) empty
  | succ n =>
    rw [rings,Finset.mem_filter]
    constructor
    · rintro ⟨hw,hr,hcard⟩
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨hr,hcard,_,Place131.shape_zero _ _⟩
    · rintro ⟨hr,hcard,live,hz⟩
      refine ⟨?_,hr,hcard⟩
      obtain ⟨m,C,rfl⟩ := hr
      rw [CycleSector132.size] at hcard
      have eqn : m+2=n := by omega
      subst n
      obtain ⟨w,hw⟩ := normalized_exists C live
      apply Finset.mem_image.mpr ⟨w,Finset.mem_univ _,?_⟩
      simpa only [shape,hz,neg_zero,Place131.shift_zero] using hw

theorem sector_bound (k N : ℕ) :
    ((CycleSector132.sector k).filter (fun s => s.card=N)).card≤6^(N-1) := by
  classical
  apply (Finset.card_le_card (t:=rings N) _).trans (count N)
  intro s hs
  obtain ⟨inSector,card⟩ := Finset.mem_filter.mp hs
  obtain ⟨inCat,ring⟩ := Finset.mem_filter.mp inSector
  obtain ⟨live,atZero,_⟩ := Catalogue131.mem_catalog.mp inCat
  exact rings_iff.mpr ⟨ring,card,live,atZero⟩

def opposite (d : Letter) : Letter := (!d.1,d.2)

theorem reversed (j : Letter) : delta (opposite j)= -delta j := by
  rcases j with ⟨b,j⟩; cases b <;> simp [delta,opposite]

def Reduced (w : Word (n+1)) := ∀ i : Fin n,w i.succ≠opposite (w i.castSucc)

theorem reduced_of_injective (w : Word (n+1)) (hw : Function.Injective (position w)) : Reduced w := by
  intro i rev
  have gap : position w i.succ.succ=position w i.castSucc.castSucc := by
    have middle : i.succ.castSucc=i.castSucc.succ := rfl
    change position w i.succ.castSucc+delta (w i.succ)=_
    rw [middle]
    change position w i.castSucc.castSucc+delta (w i.castSucc)+delta (w i.succ)=_
    rw [rev,reversed,add_neg_cancel_right]
  have bad := congrArg Fin.val (hw gap)
  simp at bad
  omega

def options (d : Letter) : {v : Letter // v≠opposite d} ≃ Fin 5 :=
  Fintype.equivFinOfCardEq (by rcases d with ⟨b,i⟩; cases b <;> fin_cases i <;> decide)

def unpack (start : Letter) (codes : Fin n → Fin 5) : Word (n+1) :=
  Fin.induction (motive:=fun _ => Letter) start (fun i old => ((options old).symm (codes i)).val)

theorem pack (w : Word (n+1)) (hw : Reduced w) :
    ∃ start codes,unpack start codes=w := by
  let codes := fun i : Fin n => options (w i.castSucc) ⟨w i.succ,hw i⟩
  refine ⟨w 0,codes,?_⟩
  funext i
  induction i using Fin.induction with
  | zero => simp [unpack]
  | succ i ih =>
    change ((options (unpack (w 0) codes i.castSucc)).symm (codes i)).val=_
    rw [ih]
    simp [codes]

theorem reduced_bound (n : ℕ) : (rings (n+2)).card≤6*5^n := by
  classical
  let f := fun p : Letter × (Fin n → Fin 5) => decoded (unpack p.1 p.2)
  have incl : rings (n+2)⊆Finset.univ.image f := by
    intro s hs
    obtain ⟨⟨m,C,rfl⟩,card,live,z⟩ := rings_iff.mp hs
    rw [CycleSector132.size] at card
    have hn : n=m+1 := by omega
    subst n
    obtain ⟨w,hw⟩ := word_exists C
    have inj : Function.Injective (position w) := by
      intro i j eqn
      apply C.sites_inj
      exact (hw i).trans ((congrArg (fun p => C.site 0+p) eqn).trans (hw j).symm)
    obtain ⟨start,codes,encoding⟩ := pack w (reduced_of_injective w inj)
    apply Finset.mem_image.mpr ⟨(start,codes),Finset.mem_univ _,?_⟩
    change decoded (unpack start codes)=_
    rw [encoding,shape_of_positions C live w hw,shape,z,neg_zero,Place131.shift_zero]
  calc
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card incl
    _ ≤ (Finset.univ : Finset (Letter × (Fin n → Fin 5))).card := Finset.card_image_le
    _ = _ := by simp [Fintype.card_prod,Fintype.card_fun,Letter]

#print axioms normalized_exists
#print axioms rings_iff
#print axioms count
#print axioms sector_bound
#print axioms reduced_bound
end
end RingCount132
