import RingCount132
import JetDisk130

namespace RingColumn132
open Sparse57 (Point)
open CycleLattice132 (carrier)
open CycleSector132 (IsRing sector)
open CyclePolynomial132 (interaction)
open RingCount132 (rings)
open JetDisk130 (c)
open scoped BigOperators
noncomputable section

theorem ring_value {s : Finset Point} (h : IsRing s) (k : ℕ) :
    c (interaction s.card) k=Orbit131.weight k s := by
  obtain ⟨m,C,rfl⟩ := h
  rw [CycleSector132.size,c,←CyclePolynomial132.all_orders C,PowerSeries.coeff_mk]

theorem vanish {s : Finset Point} (h : IsRing s) {k : ℕ} (low : k<4*s.card) :
    c (interaction s.card) k=0 := by
  rw [ring_value h k]
  obtain ⟨m,C,rfl⟩ := h
  rw [CycleSector132.size] at low
  exact CubicSupport131.cost_cutoff _ _ _ (by rwa [CycleSector132.perimeter])

theorem fiber (k n : ℕ) (nz : c (interaction n) k≠0) :
    (sector k).filter (fun s => s.card=n)=rings n := by
  classical
  ext s
  constructor
  · intro h
    obtain ⟨hs,card⟩ := Finset.mem_filter.mp h
    obtain ⟨hc,hr⟩ := Finset.mem_filter.mp hs
    obtain ⟨live,z,_⟩ := Catalogue131.mem_catalog.mp hc
    exact RingCount132.rings_iff.mpr ⟨hr,card,live,z⟩
  · intro h
    obtain ⟨hr,card,live,z⟩ := RingCount132.rings_iff.mp h
    have nzs : Orbit131.weight k s≠0 := by rwa [←ring_value hr,card]
    have entry := Catalogue131.shape_in_catalog s live nzs
    rw [Place131.shape,z,neg_zero,Place131.shift_zero] at entry
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨entry,hr⟩,card⟩

theorem column (k : ℕ) :
    (∑ s∈sector k,c (interaction s.card) k)=
      ∑ n∈Finset.range (k+1),((rings n).card:ℝ)*c (interaction n) k := by
  classical
  let t := Finset.range (k+1)
  let a := fun n => c (interaction n) k
  change (∑ s∈sector k,a s.card)=∑ n∈t,((rings n).card:ℝ)*a n
  calc
    _ = ∑ s∈sector k,∑ n∈t,if s.card=n then a n else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.sum_ite_eq,t,Finset.mem_range]
      split_ifs with h
      · rfl
      · exact vanish (Finset.mem_filter.mp hs).2 (by omega)
    _ = ∑ n∈t,∑ s∈sector k,if s.card=n then a n else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases nz : a n=0
      · simp [nz]
      · rw [←Finset.sum_filter,fiber k n nz,Finset.sum_const,nsmul_eq_mul]

#print axioms vanish
#print axioms column
end
end RingColumn132
