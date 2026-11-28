import CyclePolynomial132
import BranchSectors132

namespace CycleSector132
open Sparse57 (Point)
open CycleTrace132 CycleLattice132 CyclePolynomial132 CubicSupport131
open scoped BigOperators
noncomputable section

def IsRing (s : Finset Point) : Prop := ∃ (m : Nat) (C : CycleLattice132.Ring (m+2)),carrier C=s

theorem size (C : CycleLattice132.Ring n) : (carrier C).card=n+1 := by
  rw [carrier,Finset.card_image_of_injective _ C.sites_inj]; simp

theorem perimeter (C : CycleLattice132.Ring n) : per (carrier C)=4*(n+1) := by
  have site_in (i : Fin (n+1)) : C.site i∈carrier C := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have full : CycleMobius132.starts C (carrier C)=Finset.univ := by
    ext i; simp [CycleMobius132.starts,site_in]
  have count := congrArg Finset.card (CycleMobius132.edge_image C (Finset.Subset.refl (carrier C)))
  rw [full,Finset.card_image_of_injective _ C.bonds_inj,Finset.card_univ,Fintype.card_fin] at count
  have idn := GraphWeight131.perimeter_edges (carrier C)
  rw [size,←count] at idn; omega

theorem not_path (C : CycleLattice132.Ring n) (w : List DirectedFamily131.Dir) :
    carrier C≠DirectedFamily131.path w := by
  intro h
  have count (u : List DirectedFamily131.Dir) : (DirectedFamily131.path u).card=u.length+1 := by
    induction u with
    | nil => simp [DirectedFamily131.path]
    | cons d u ih => rw [DirectedFamily131.path,Finset.card_insert_of_not_mem (DirectedFamily131.not_old d u),ih]; rfl
  have eqn := size C
  rw [h,count] at eqn
  have wall := perimeter C
  rw [h,(DirectedFamily131.valid w).2] at wall
  omega

theorem no_tripod (C : CycleLattice132.Ring n) (p : Point) (hp : p∈carrier C) (f : Fin 3 → Point)
    (hf : ∀ i,f i∈carrier C) (inj : Function.Injective f) (touch : ∀ i,AnimalSize131.Adj p (f i)) : False := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  have code (d : Fin 3) : ∃ j,C.site j=f d := by obtain ⟨j,_,h⟩ := Finset.mem_image.mp (hf d); exact ⟨j,h⟩
  choose j hj using code
  have opts (d : Fin 3) : j d=next i ∨ j d=i-1 := by
    have near := touch d
    rw [←hj,CycleArc132.neighbours] at near
    rcases near with g|g
    · exact Or.inl g.symm
    · exact Or.inr (eq_sub_of_add_eq g)
  have collision : ∀ b : Fin 3 → Bool,∃ d e,d≠e ∧ b d=b e := by decide
  obtain ⟨d,e,ne,eqn⟩ := collision (fun a => decide (j a=next i))
  have same : j d=j e := by by_cases ad : j d=next i <;> by_cases ae : j e=next i <;> simp [ad,ae] at eqn <;> rcases opts d with h|h <;> rcases opts e with g|g <;> simp_all
  exact ne (inj ((hj d).symm.trans ((congrArg C.site same).trans (hj e))))

theorem not_tri (C : CycleLattice132.Ring n) (e : BranchSigns132.Sign) (l : BranchBulk132.Lengths) :
    carrier C≠BranchSigns132.tri e l := by
  intro eqn
  let f := BranchSigns132.reflect e l
  have orig : (0:Point)∈BranchBulk132.shape3 l := (TripodFamily131.mem _ _ _ _ _ _).mpr (by omega)
  have center : f 0∈carrier C := eqn ▸ Finset.mem_image_of_mem _ orig
  have members (d : Fin 3) : f (BranchSectors132.spoke d)∈carrier C := eqn ▸ Finset.mem_image_of_mem _ (BranchSectors132.arms_have l d)
  have distinct : ∀ a b : Fin 3,BranchSectors132.spoke a=BranchSectors132.spoke b → a=b := by decide
  have tips (d : Fin 3) : Incident102.tip ((0:Point),d)=BranchSectors132.spoke d := by fin_cases d <;> decide
  apply no_tripod C (f 0) center (fun d => f (BranchSectors132.spoke d)) members
  · intro i j eqp; exact distinct i j ((Function.LeftInverse.injective (BranchSigns132.invol e l)) eqp)
  · intro d; rw [←tips]; exact BranchSigns132.along e l 0 d

def sector (k : Nat) := by classical exact (Catalogue131.catalog k).filter IsRing
def original (k : Nat) := Catalogue131.catalog k \ (DirectedSector131.sector k ∪ BranchSectors132.sector k)
def rest (k : Nat) := ∑ s∈original k \ sector k,Orbit131.weight k s

theorem subset_rest (k : Nat) : sector k⊆original k := by
  classical
  intro s hs
  obtain ⟨cat,m,C,rfl⟩ := Finset.mem_filter.mp hs
  apply Finset.mem_sdiff.mpr ⟨cat,?_⟩
  intro old
  rcases Finset.mem_union.mp old with walk|tripod
  · obtain ⟨_,w,g⟩ := DirectedSector131.selected.mp walk
    exact not_path C w g.symm
  · obtain ⟨⟨e,l⟩,_,g⟩ := Finset.mem_image.mp (Finset.mem_inter.mp tripod).2
    exact not_tri C e l g.symm

theorem split (k : Nat) :
    BranchSectors132.rest k=(∑ s∈sector k,PowerSeries.coeff ℝ k (interaction s.card))+rest k := by
  classical
  have each (s : Finset Point) (hs : s∈sector k) : Orbit131.weight k s=PowerSeries.coeff ℝ k (interaction s.card) := by
    obtain ⟨_,m,C,rfl⟩ := Finset.mem_filter.mp hs
    rw [size,←all_orders C,PowerSeries.coeff_mk]
  change (∑ s∈original k,Orbit131.weight k s)=_
  rw [←Finset.sum_congr (rfl : sector k=sector k) each,rest,add_comm,Finset.sum_sdiff (subset_rest k)]

end
end CycleSector132
