import Grid228
import Ising228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

abbrev Bond (L:ℕ) := Tor L × Fin 3
def tailV (L:ℕ) (e:Bond L) : Tor L := e.1
def headV (L:ℕ) (e:Bond L) : Tor L := e.1+dir L e.2

variable (L:ℕ) [NeZero L]
theorem noLoops (h:1<L) : ∀e∈(univ:Finset (Bond L)),tailV L e≠headV L e := by
  intro e _ g
  have t : dir L e.2=0 := add_left_cancel (a:=e.1) (by simpa [headV,tailV] using g.symm)
  have s : (1:ZMod L)=0 := by simpa [dir] using congrFun t e.2
  have z := ZMod.val_natCast_of_lt h
  rw [Nat.cast_one,s,ZMod.val_zero] at z
  contradiction

def edges (S:Finset (Tor L)) := cutSize (tailV L) (headV L) univ S

theorem edgesSum (S:Finset (Tor L)) : edges L S=∑v,∑d,edgeCost S v (v+dir L d) := by
  simp only [edges,cutSize,card_filter,Fintype.sum_prod_type,edgeCost,tailV,headV,ite_not]

theorem repMem (S:Finset (Tor L)) (v:Tor L) : rep L v∈S.image (rep L) ↔ v∈S := by
  constructor
  · intro p
    obtain ⟨w,h,e⟩ := mem_image.mp p
    exact (repInj L e) ▸ h
  · exact mem_image_of_mem _

theorem repEdges (S:Finset (Tor L)) :
    energy (cube L) (jump L) (S.image (rep L))=edges L S := by
  rw [edgesSum,energy,cube,sum_image (fun _ _ _ _ e=>repInj L e)]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro d _
  simp only [edgeCost,←repStep,repMem]

theorem sumReps (p:Finset Point → Polynomial ℂ) :
    ∑S∈(cube L).powerset,p S = ∑S:Finset (Tor L),p (S.image (rep L)) := by
  symm
  apply sum_bij (fun S _=> S.image (rep L))
  · intro S _
    exact mem_powerset.mpr (image_subset_image (subset_univ S))
  · exact fun _ _ _ _ e=>image_injective (repInj L) e
  · intro T h
    refine ⟨univ.filter (fun x=>rep L x∈T),mem_univ _,?_⟩
    ext x
    constructor
    · intro u
      obtain ⟨w,hw,rfl⟩ := mem_image.mp u
      exact (mem_filter.mp hw).2
    · intro hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_powerset.mp h hx)
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hx⟩,rfl⟩
  · exact fun _ _=>rfl

def torPoly (q:ℝ) := isingPoly (tailV L) (headV L) univ q
def torTerm (q:ℝ) (S:Finset (Tor L)) : Polynomial ℂ := C ((q:ℂ)^edges L S)*X^S.card
def torPin (q:ℝ) (v:Tor L) : Polynomial ℂ :=
  ∑S:Finset (Tor L),if v∈S then torTerm L q S else 0

theorem repCell (q:ℝ) (S:Finset (Tor L)) :
    cell q (cube L) (jump L) (S.image (rep L))=torTerm L q S := by
  rw [cell,repEdges,card_image_of_injective _ (repInj L),torTerm]

theorem torBulk (q:ℝ) : bulk (q:ℂ) (cube L) (jump L) = torPoly L q := by
  rw [bulk,sumReps]
  exact sum_congr rfl (fun S _=>repCell L q S)

theorem torPinned (q:ℝ) (v:Tor L) :
    pinned (q:ℂ) (cube L) (jump L) (rep L v) = torPin L q v := by
  rw [pinned,sumReps]
  simp only [repMem,repCell,torPin]

theorem unitCoeff (q:ℝ) : (torPoly L q).coeff 0=1 := by
  rw [torPoly,isingPoly,finset_sum_coeff,sum_eq_single (∅:Finset (Tor L))]
  · simp [coeff_C_mul_X_pow,cutSize]
  · intro S _ h
    rw [coeff_C_mul_X_pow,if_neg]
    exact fun e=>h (card_eq_zero.mp e.symm)
  · simp

#print axioms noLoops
#print axioms repEdges
#print axioms torBulk
#print axioms torPinned
#print axioms unitCoeff

end Audit228
end
