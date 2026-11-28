import BranchHull132
import Orbit131
import RodBranch131

namespace BranchWeight132
open Sparse57 (Point)
open TripodFamily131 BranchHull132 CubicSupport131 Linked131 AnimalSize131 PowerSeries
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

/-- A zeta sum restricted to supports containing all marked vertices. -/
def marked (f : Finset Point → ℝ) (s pins : Finset Point) :=
  ∑ t∈s.powerset,if pins⊆t then f t else 0

theorem erased_powerset (s : Finset Point) (v : Point) :
    (s.erase v).powerset=s.powerset.filter (fun t => v∉t) := by
  ext t
  simp only [Finset.mem_powerset,Finset.mem_filter]
  constructor
  · intro h
    exact ⟨h.trans (Finset.erase_subset _ _),fun hv => (Finset.mem_erase.mp (h hv)).1 rfl⟩
  · rintro ⟨sub,off⟩ x hx
    exact Finset.mem_erase.mpr ⟨fun eqn => off (eqn ▸ hx),sub hx⟩

theorem mark_one (f : Finset Point → ℝ) (s pins : Finset Point) (v : Point) :
    marked f s pins-marked f (s.erase v) pins=marked f s (insert v pins) := by
  unfold marked
  rw [erased_powerset,Finset.sum_filter,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases at_v : v∈t <;> by_cases keep : pins⊆t <;> simp [Finset.insert_subset_iff,at_v,keep]

theorem unrestricted (s : Finset Point) (k : ℕ) :
    coeff ℝ k (F per s)=marked (weight k) s ∅ := by
  rw [energy_coefficient (show s⊆s from Finset.Subset.rfl) k,marked]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Finset.empty_subset,if_true]
  exact Orbit131.ambient_weight (Finset.mem_powerset.mp ht) k

def difference {R : Type*} [Sub R] (E : ℕ → ℕ → ℕ → R) (a b c : ℕ) :=
  ((E (a+1) (b+1) (c+1)-E a (b+1) (c+1))-(E (a+1) b (c+1)-E a b (c+1)))-
  ((E (a+1) (b+1) c-E a (b+1) c)-(E (a+1) b c-E a b c))

def E (a b c : ℕ) := F per (arms a b c)

theorem three_marks (f : Finset Point → ℝ) (a b c : ℕ) :
    difference (fun i j l => marked f (arms i j l) ∅) a b c=
      marked f (arms (a+1) (b+1) (c+1)) {zend (c+1),yend (b+1),xend (a+1)} := by
  have x (j l : ℕ) : marked f (arms (a+1) j l) ∅-marked f (arms a j l) ∅=
      marked f (arms (a+1) j l) {xend (a+1)} := by
    simpa only [erase_x] using
      mark_one f (arms (a+1) j l) ∅ (xend (a+1))
  have y (l : ℕ) : marked f (arms (a+1) (b+1) l) {xend (a+1)}-
      marked f (arms (a+1) b l) {xend (a+1)}=
      marked f (arms (a+1) (b+1) l) {yend (b+1),xend (a+1)} := by
    simpa only [erase_y] using mark_one f (arms (a+1) (b+1) l) {xend (a+1)} (yend (b+1))
  simp only [difference,x,y]
  simpa only [erase_z] using
    mark_one f (arms (a+1) (b+1) (c+1)) {yend (b+1),xend (a+1)} (zend (c+1))

theorem physical (a b c k : ℕ) :
    coeff ℝ k (difference E a b c)=weight k (arms (a+1) (b+1) (c+1)) := by
  have expansion : coeff ℝ k (difference E a b c)=
      difference (fun i j l => marked (weight k) (arms i j l) ∅) a b c := by
    simp only [difference,E,map_sub,unrestricted]
  rw [expansion,three_marks,marked]
  let s := arms (a+1) (b+1) (c+1)
  have pins : {zend (c+1),yend (b+1),xend (a+1)}⊆s := by
    simp [s,Finset.insert_subset_iff,zend,yend,xend,TripodFamily131.mem]
    omega
  rw [Finset.sum_eq_single s,if_pos pins]
  · intro t ht neq
    split_ifs with have_pins
    · by_contra nonzero
      have points : zend (c+1)∈t ∧ yend (b+1)∈t ∧ xend (a+1)∈t := by
        simpa [Finset.insert_subset_iff] using have_pins
      have grow := grow_nonzero (s:=t) ⟨_,points.1⟩ Finset.Subset.rfl k nonzero
      exact neq (hull grow (Finset.mem_powerset.mp ht) points.2.2 points.2.1 points.1)
    · rfl
  · intro notself
    exact (notself (Finset.mem_powerset.mpr Finset.Subset.rfl)).elim

def Qarm (a b c : ℕ) := Q per (arms a b c)

theorem E_log (a b c : ℕ) : E a b c=RodBranch131.gain (Qarm a b c) := by
  have numer : energyNum per (arms a b c)=2*Pressure131.E (Qarm a b c) := by
    unfold Qarm Q energyNum
    rw [Pressure131.E_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Pressure131.E_pow]
    simp [map_mul,mul_assoc]
  unfold E F
  rw [numer]
  rfl

end
end BranchWeight132
