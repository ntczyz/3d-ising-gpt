import AllPaths132

namespace PathCatalogue132
open Sparse57 (Point)
open AllPaths132 (IsPath Model)
open RodTransfer131 (rod)
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

def paths (n : ℕ) : Finset (Finset Point) := by
  classical
  exact (RingCount132.candidates n).filter (fun s => IsPath s ∧ s.card=n+1)

theorem count (n : ℕ) : (paths n).card≤6^n := by
  classical
  exact (Finset.card_filter_le _ _).trans (RingCount132.candidates_bound n)

theorem paths_iff {n : ℕ} {s : Finset Point} :
    s∈paths n ↔ IsPath s ∧ s.card=n+1 ∧ ∃ h:s.Nonempty,Place131.corner s h=0 := by
  classical
  rw [paths,Finset.mem_filter]
  constructor
  · rintro ⟨hw,hr,hcard⟩
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨hr,hcard,_,Place131.shape_zero _ _⟩
  · rintro ⟨hr,card,live,z⟩
    refine ⟨?_,hr,card⟩
    obtain ⟨m,⟨C⟩⟩ := hr
    have eqn := AllPaths132.size C
    obtain rfl : m=n := by omega
    obtain ⟨w,hw⟩ := AllPaths132.normalized C live
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,by simpa [Place131.shape,z] using hw⟩

def sector (k : ℕ) := by classical exact (Catalogue131.catalog k).filter IsPath

theorem path_value {s : Finset Point} (h : IsPath s) (k : ℕ) :
    weight k s=weight k (rod s.card) := by
  obtain ⟨m,⟨C⟩⟩ := h
  rw [AllPaths132.size C,AllPaths132.weight C]

theorem vanish {s : Finset Point} (h : IsPath s) {k : ℕ} (low : k<4*(s.card-1)+6) :
    weight k s=0 := by
  obtain ⟨m,⟨C⟩⟩ := h
  rw [AllPaths132.size C] at low
  exact CubicSupport131.cost_cutoff _ _ _ (by rw [AllPaths132.perimeter C]; omega)

theorem fiber (k n : ℕ) (nz : weight k (rod (n+1))≠0) :
    (sector k).filter (fun s => s.card-1=n)=paths n := by
  classical
  ext s
  constructor
  · intro h
    obtain ⟨hs,card⟩ := Finset.mem_filter.mp h
    obtain ⟨hc,hr⟩ := Finset.mem_filter.mp hs
    obtain ⟨live,z,_⟩ := Catalogue131.mem_catalog.mp hc
    have pos := Finset.card_pos.mpr live
    exact paths_iff.mpr ⟨hr,by omega,live,z⟩
  · intro h
    obtain ⟨hr,card,live,z⟩ := paths_iff.mp h
    have nzs : weight k s≠0 := by rwa [path_value hr,card]
    have entry := Catalogue131.shape_in_catalog s live nzs
    rw [Place131.shape,z,neg_zero,Place131.shift_zero] at entry
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨entry,hr⟩,by omega⟩

theorem column (k : ℕ) :
    (∑ s∈sector k,weight k s)=
      ∑ n∈Finset.range (k+1),((paths n).card:ℝ)*weight k (rod (n+1)) := by
  classical
  let t := Finset.range (k+1)
  let a := fun n => weight k (rod (n+1))
  change (∑ s∈sector k,weight k s)=∑ n∈t,((paths n).card:ℝ)*a n
  calc
    _ = ∑ s∈sector k,∑ n∈t,if s.card-1=n then a n else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      have h := (Finset.mem_filter.mp hs).2
      simp only [Finset.sum_ite_eq,t,Finset.mem_range]
      split_ifs with small
      · obtain ⟨m,⟨C⟩⟩ := h
        simp only [AllPaths132.size C,Nat.add_sub_cancel,a,AllPaths132.weight C]
      · exact vanish h (by omega)
    _ = ∑ n∈t,∑ s∈sector k,if s.card-1=n then a n else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases nz : a n=0
      · simp [nz]
      · rw [←Finset.sum_filter,fiber k n nz,Finset.sum_const,nsmul_eq_mul]

#print axioms paths_iff
#print axioms count
#print axioms column
end
end PathCatalogue132
