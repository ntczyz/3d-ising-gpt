import RodBranch131
import LowerDim131

namespace RodInteraction131
open scoped BigOperators
open Sparse57 (Point)
open Place131 CubicSupport131 Linked131 RodTransfer131 PowerSeries AnimalSize131
open Orbit131 (weight)
noncomputable section

def localE (s : Finset Point) (k : ℕ) := coeff ℝ k (F per s)
theorem eval (s : Finset Point) (k : ℕ) : localE s k=zeta (weight k) s := by
  rw [localE,energy_coefficient (Finset.Subset.rfl (s:=s)) k]
  exact Finset.sum_congr rfl (fun t ht => Orbit131.ambient_weight (Finset.mem_powerset.mp ht) k)

def sliding (n : ℕ) := shift (1,0,0) (rod n)
theorem sliding_mem (n : ℕ) (x y z : ℤ) : (x,y,z)∈sliding n ↔
    2≤x ∧ x≤(n:ℤ)+1 ∧ y=1 ∧ z=1 := by
  unfold sliding shift
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b,c⟩,h,e⟩
    rw [rod_mem] at h
    simp only [Prod.mk_add_mk,Prod.mk.injEq,zero_add] at e
    omega
  · intro h
    refine ⟨(x-1,y,z),(rod_mem _ _ _ _).mpr (by omega),?_⟩
    simp [Prod.mk_add_mk]

theorem sliding_value (n k : ℕ) : localE (sliding n) k=localE (rod n) k :=
  congrArg (coeff ℝ k) (Orbit131.energy_shift _ _)

theorem contains_all (n : ℕ) {s : Finset Point} (sub : s⊆rod (n+2)) (g : Grow s)
    (left : ¬s⊆rod (n+1)) (right : ¬s⊆sliding (n+1)) : s=rod (n+2) := by
  obtain ⟨⟨x,y,z⟩,hp,off⟩ := Finset.not_subset.mp left
  obtain ⟨⟨u,v,t⟩,hq,off2⟩ := Finset.not_subset.mp right
  have a := (rod_mem _ _ _ _).mp (sub hp)
  have b := (rod_mem _ _ _ _).mp (sub hq)
  rw [rod_mem] at off
  rw [sliding_mem] at off2
  push_cast at *
  have hi : x=(n:ℤ)+2 := by omega
  have lo : u=1 := by omega
  apply Finset.Subset.antisymm sub
  rintro ⟨i,j,k⟩ h
  have he := (rod_mem _ _ _ _).mp h
  push_cast at he
  have lm : u∈layers s 0 := Finset.mem_image_of_mem (FiberSize131.axis 0) hq
  have hm : x∈layers s 0 := Finset.mem_image_of_mem (FiberSize131.axis 0) hp
  obtain ⟨⟨ex,ey,ez⟩,inside,at_i⟩ := Finset.mem_image.mp
    (layers_interval g 0 u lm x hm i (by omega) (by omega))
  have mem := (rod_mem _ _ _ _).mp (sub inside)
  change ex=i at at_i
  have eqn : (ex,ey,ez)=(i,j,k) := by aesop
  rwa [←eqn]

theorem isolated (n k : ℕ) : weight k (rod (n+2)) =
    localE (rod (n+2)) k-2*localE (rod (n+1)) k+localE (rod n) k := by
  classical
  let U:=rod (n+2)
  let L:=rod (n+1)
  let R:=sliding (n+1)
  let I:=sliding n
  have l : L⊆U := by
    rintro ⟨i,j,k⟩ h; rw [rod_mem] at h ⊢; push_cast at *; omega
  have r : R⊆U := by
    rintro ⟨i,j,k⟩ h; rw [sliding_mem] at h; rw [rod_mem]; push_cast at *; omega
  have cap : I=L∩R := by
    ext ⟨i,j,k⟩
    simp only [I,L,R,Finset.mem_inter,sliding_mem,rod_mem]; push_cast; omega
  have ip : I⊆U := cap ▸ (Finset.inter_subset_left L R).trans l
  have nL : ¬U⊆L := by
    intro h
    have witness : ((n:ℤ)+2,1,1)∈U := (rod_mem (n+2) ((n:ℤ)+2) 1 1).mpr (by norm_num; omega)
    have e := (rod_mem _ _ _ _).mp (h witness); push_cast at e; omega
  have nR : ¬U⊆R := by
    intro h
    have witness : ((1:ℤ),1,1)∈U := (rod_mem (n+2) 1 1 1).mpr (by norm_num; omega)
    have e := (sliding_mem _ _ _ _).mp (h witness); omega
  have sum (t : Finset Point) (sub : t⊆U) : localE t k=
      ∑ s∈U.powerset,if s⊆t then weight k s else 0 := (eval _ _).trans (restrict_sum _ sub).symm
  have comb : localE U k-localE L k-localE R k+localE I k=weight k U := by
    rw [eval,sum L l,sum R r,sum I ip,zeta,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,
      ←Finset.sum_add_distrib,Finset.sum_eq_single_of_mem U (Finset.mem_powerset.mpr Finset.Subset.rfl)]
    · simp [cap,nL,nR,Finset.subset_inter_iff]
    · intro s hs ne
      simp only [cap,Finset.subset_inter_iff]
      by_cases sl : s⊆L <;> by_cases sr : s⊆R <;> simp [sl,sr]
      by_contra nz
      have nonempty : s.Nonempty := by
        by_contra bad
        rw [Finset.not_nonempty_iff_eq_empty.mp bad,Catalogue131.weight_empty] at nz
        exact nz rfl
      exact ne (contains_all n (Finset.mem_powerset.mp hs)
        (grow_nonzero nonempty Finset.Subset.rfl k nz) sl sr)
  dsimp only [U,L,R,I] at comb
  rw [sliding_value,sliding_value] at comb
  linarith only [comb]
end
end RodInteraction131
