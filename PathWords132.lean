import PathSector132
import GrowDecision131

namespace PathWords132
open Sparse57 (Point)
open AnimalSize131 (Adj)
open RingCount132 (Word position visited decoded)
open AllPaths132 (IsPath Model)
noncomputable section

def valid (w : Word n) := ∀ i j,
  (position w i=position w j → i=j) ∧
  (GrowDecision131.near (position w i) (position w j) ↔ i.val+1=j.val ∨ j.val+1=i.val)

instance (w : Word n) : Decidable (valid w) := inferInstanceAs (Decidable (∀ i j : Fin (n+1),
  (position w i=position w j → i=j) ∧
  (GrowDecision131.near (position w i) (position w j) ↔ i.val+1=j.val ∨ j.val+1=i.val)))

theorem shift_adj (g p q : Point) : Adj (g+p) (g+q) ↔ Adj p q := by
  have slide (a : Point) (j : Fin 3) : Incident102.tip (g+a,j)=g+Incident102.tip (a,j) :=
    Orbit131.tip_shift g (a,j)
  simp only [DirectedRod131.adj_spec,slide,add_right_inj]

theorem code_eq {s : Finset Point} (C : Model n s) (w : Word n) (h : ∀ i,C.site i=C.site 0+position w i)
    (ne : s.Nonempty) : decoded w=Place131.shape s ne := by
  have region : s=Place131.shift (C.site 0) (visited w) := by
    apply C.cover.symm.trans
    rw [visited,Place131.shift,Finset.image_image]
    exact Finset.image_congr (fun i _ => h i)
  have equal {a b : Finset Point} (ha : a.Nonempty) (hb : b.Nonempty) (eqn : a=b) :
      Place131.shape a ha=Place131.shape b hb := by subst b; rfl
  apply Eq.trans _ (equal (Place131.nonempty_shift (RingCount132.visited_live w) (C.site 0)) ne region.symm)
  unfold decoded Place131.shape
  rw [Place131.corner_shift,Place131.shift_shift]
  congr 1
  abel

def catalogue (n : ℕ) := ((Finset.univ : Finset (Word n)).filter valid).image decoded

theorem complete (n : ℕ) : PathCatalogue132.paths n=catalogue n := by
  ext s
  constructor
  · intro hs
    obtain ⟨⟨m,⟨C⟩⟩,card,ne,z⟩ := PathCatalogue132.paths_iff.mp hs
    have sz := AllPaths132.size C
    have hn : m=n := by omega
    subst m
    obtain ⟨w,hw⟩ := AllPaths132.positions C
    refine Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · intro i j
      constructor
      · intro eqn; exact C.injective ((hw i).trans ((congrArg (fun p => C.site 0+p) eqn).trans (hw j).symm))
      · rw [GrowDecision131.near_adj,←shift_adj (C.site 0),←hw i,←hw j,C.contact]
    · simpa [Place131.shape,z] using code_eq C w hw ne
  · intro hs
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hs
    have h := (Finset.mem_filter.mp hw).2
    let g := -(Place131.corner (visited w) (RingCount132.visited_live w))
    let site := fun i => g+position w i
    have inj : Function.Injective site := fun i j eqn => (h i j).1 (add_left_cancel eqn)
    have cert : Model n (decoded w) := {
      site := site
      injective := inj
      cover := by simp [decoded,Place131.shape,Place131.shift,visited,Finset.image_image,site,g,Function.comp_def]
      contact := fun i j => (shift_adj g _ _).trans (GrowDecision131.near_adj.symm.trans (h i j).2) }
    exact PathCatalogue132.paths_iff.mpr ⟨⟨n,⟨cert⟩⟩,AllPaths132.size cert,_,Place131.shape_zero _ _⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem small : (catalogue 0).card=1 ∧ (catalogue 1).card=3 ∧ (catalogue 2).card=15 := by decide

#print axioms complete
#print axioms small
end
end PathWords132
