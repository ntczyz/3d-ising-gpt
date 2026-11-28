import BranchClosed132
import ShapeLimit131

namespace BranchBulk132
open Sparse57 (Point)
open BranchHull132 BranchClosed132 BranchPort132 TripodFamily131 Catalogue131 Place131
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

abbrev Lengths := ℕ × ℕ × ℕ
def shape3 (p : Lengths) := arms (p.1+1) (p.2.1+1) (p.2.2+1)

theorem subset_dims {p q : Lengths} (sub : shape3 p⊆shape3 q) :
    p.1≤q.1 ∧ p.2.1≤q.2.1 ∧ p.2.2≤q.2.2 := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨x,y,z⟩ := q
  have hx : xend (a+1)∈shape3 (a,b,c) := (TripodFamily131.mem (a+1) (b+1) (c+1) _ _ _).mpr (by omega)
  have hy : yend (b+1)∈shape3 (a,b,c) := (TripodFamily131.mem (a+1) (b+1) (c+1) _ _ _).mpr (by omega)
  have hz : zend (c+1)∈shape3 (a,b,c) := (TripodFamily131.mem (a+1) (b+1) (c+1) _ _ _).mpr (by omega)
  have l := sub hx
  have m := sub hy
  have n := sub hz
  simp only [xend,yend,zend,shape3,TripodFamily131.mem,Nat.cast_add,Nat.cast_one] at l m n
  dsimp only
  omega

theorem shape_inj : Function.Injective shape3 := by
  intro p q eqn
  have h := subset_dims eqn.le
  have g := subset_dims eqn.ge
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem lower_corner (p : Lengths) : ∃ h : (shape3 p).Nonempty, corner (shape3 p) h=0 := by
  have hz : (0:Point)∈shape3 p := (TripodFamily131.mem _ _ _ _ _ _).mpr (by omega)
  have h : (shape3 p).Nonempty := ⟨_,hz⟩
  have low (f : Point → ℤ) (at0 : f 0=0) (ge : ∀ x∈shape3 p,0≤f x) : lo (shape3 p) h f=0 := by
    obtain ⟨x,hx,e⟩ := lo_hit _ h f
    exact le_antisymm ((below hz f).trans_eq at0) (e ▸ ge x hx)
  have hi {x y z : ℤ} (s : (x,y,z)∈shape3 p) : 0≤x ∧ 0≤y ∧ 0≤z := by
    have g := (TripodFamily131.mem _ _ _ _ _ _).mp s
    omega
  refine ⟨h,?_⟩
  have lx := low X rfl (fun ⟨x,y,z⟩ ht => (hi (x:=x) (y:=y) (z:=z) ht).1)
  have ly := low Y rfl (fun ⟨x,y,z⟩ ht => (hi (x:=x) (y:=y) (z:=z) ht).2.1)
  have lz := low Z rfl (fun ⟨x,y,z⟩ ht => (hi (x:=x) (y:=y) (z:=z) ht).2.2)
  rw [corner,lx,ly,lz]
  rfl

def indices (k : ℕ) := Finset.range (k+1) ×ˢ (Finset.range (k+1) ×ˢ Finset.range (k+1))
def family (k : ℕ) := (indices k).image shape3
def rest (k : ℕ) := ∑ s∈catalog k \ family k,weight k s

theorem thermal (k : ℕ) : 3*(CubicBranch130.coeff k:ℝ)=
    PowerSeries.coeff ℝ k (RodBranch131.gain (correction limitPort))+rest k := by
  have live {s : Finset Point} (hs : s∈family k) (nz : weight k s≠0) : s∈catalog k := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ne,corner0⟩ := lower_corner p
    have entry := shape_in_catalog _ ne nz
    simpa only [shape,corner0,neg_zero,shift_zero] using entry
  have agree : (∑ s∈catalog k ∩ family k,weight k s)=∑ s∈family k,weight k s := by
    apply Finset.sum_subset (Finset.inter_subset_right _ _)
    intro s hs off
    by_contra nz
    exact off (Finset.mem_inter.mpr ⟨live hs nz,hs⟩)
  have total : (∑ s∈family k,weight k s)=PowerSeries.coeff ℝ k (RodBranch131.gain (correction limitPort)) := by
    rw [family,Finset.sum_image (fun _ _ _ _ eqn => shape_inj eqn),indices,Finset.sum_product]
    simp_rw [Finset.sum_product]
    exact resummed k k (by omega)
  rw [←ShapeLimit131.bulk,←Finset.sum_inter_add_sum_diff (catalog k) (family k),agree,total]
  rfl

end
end BranchBulk132
