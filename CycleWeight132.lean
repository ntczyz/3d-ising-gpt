import CycleArc132
namespace CycleWeight132
open Sparse57 (Point)
open CutCount131 CubicSupport131 CycleTrace132 CycleLattice132 CycleMobius132 CycleArc132
open RodInteraction131 (localE)
open RodTransfer131 (rod)
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

theorem offset (base : Fin (n+1)) (t : Nat) (ht : t≤n) :
    (pos base t-base).val=t := by
  simp [pos,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : t<n+1)]

theorem offset_eq (a base : Fin (n+1)) (t : Nat) (ht : t≤n) :
    (a-base).val=t ↔ a=pos base t := by
  constructor
  · intro h; rw [←at_offset a base,h]
  · rintro rfl; exact offset base t ht

theorem arc_at (C : CycleLattice132.Ring n) (base i : Fin (n+1)) (skip h : Nat) (room : h+skip≤n) :
    C.site i∈(rod h).image (embed C base skip) ↔ skip<(i-base).val ∧ (i-base).val≤h+skip := by
  constructor
  · intro h
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h
    obtain ⟨vl,vu,_⟩ := rod_read _ _ hv
    have p : pos base (v.1.toNat+skip)=i := C.sites_inj e
    rw [←p,offset _ _ (by omega)]
    omega
  · rintro ⟨lo,hi⟩
    let j := (i-base).val-skip
    have span : 1≤j ∧ j≤h := by dsimp only [j]; omega
    refine Finset.mem_image.mpr ⟨((j:ℤ),1,1),(RodTransfer131.rod_mem _ _ _ _).mpr ⟨by omega,by omega,rfl,rfl⟩,?_⟩
    simp only [embed,Int.toNat_natCast]
    rw [show j+skip=(i-base).val by dsimp only [j]; omega,at_offset]

theorem arc_sub (C : CycleLattice132.Ring n) (base : Fin (n+1)) (skip h : Nat) :
    (rod h).image (embed C base skip)⊆carrier C := by
  intro p hp; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem single_arc (C : CycleLattice132.Ring n) (base : Fin (n+1)) :
    (rod n).image (embed C base 0)=del C base := by
  ext p
  by_cases hp : p∈carrier C
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    have hi : C.site i∈carrier C := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have e0 : (i-base).val=0 ↔ i=base := by simpa [pos] using offset_eq i base 0 (by omega)
    have lim := (i-base).isLt
    rw [arc_at _ _ _ _ _ (by omega),del,Finset.mem_erase]
    simp only [C.sites_inj.eq_iff,hi,and_true,Nat.add_zero]
    simp only [ne_eq,C.sites_inj.eq_iff,←e0]
    omega
  · exact iff_of_false (fun h => hp (arc_sub C base 0 n h)) (fun h => hp (Finset.erase_subset _ _ h))

theorem double_arc (C : CycleLattice132.Ring (m+2)) (base : Fin (m+2+1)) :
    (rod (m+1)).image (embed C base 1)=delPair C base := by
  ext p
  by_cases hp : p∈carrier C
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    have hi : C.site i∈carrier C := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have e0 : (i-base).val=0 ↔ i=base := by simpa [pos] using offset_eq i base 0 (by omega)
    have e1 : (i-base).val=1 ↔ i=next base := by simpa [pos,next] using offset_eq i base 1 (by omega)
    have lim := (i-base).isLt
    rw [arc_at _ _ _ _ _ (by omega),delPair,del,Finset.mem_erase,Finset.mem_erase]
    simp only [C.sites_inj.eq_iff,hi,and_true]
    simp only [ne_eq,C.sites_inj.eq_iff,←e1,←e0]
    omega
  · exact iff_of_false (fun h => hp (arc_sub C base 1 (m+1) h))
      (fun h => hp (Finset.erase_subset _ _ (Finset.erase_subset _ _ h)))

-- Exact connected local internal-energy coefficient of any induced cubic ring.
theorem irreducible (C : CycleLattice132.Ring (m+2)) (k : Nat) :
    weight k (carrier C)=localE (carrier C) k-
      ((m+3:Nat):ℝ)*(localE (rod (m+2)) k-localE (rod (m+1)) k) := by
  have one (i : Fin (m+2+1)) : localE (del C i) k=localE (rod (m+2)) k := by
    rw [←single_arc C i]; exact arc_energy C i 0 _ _ (by omega)
  have two (i : Fin (m+2+1)) : localE (delPair C i) k=localE (rod (m+1)) k := by
    rw [←double_arc C i]; exact arc_energy C i 1 _ _ (by omega)
  rw [←mobius C k]
  simp only [one,two,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast; ring

theorem formal (C : CycleLattice132.Ring (m+2)) :
    PowerSeries.mk (fun k => weight k (carrier C))=Linked131.F per (carrier C)-
      PowerSeries.C ℝ ((m+3:Nat):ℝ)*(Linked131.F per (rod (m+2))-Linked131.F per (rod (m+1))) := by
  ext k
  simp only [PowerSeries.coeff_mk,map_sub,PowerSeries.coeff_C_mul]
  exact irreducible C k

end
end CycleWeight132
