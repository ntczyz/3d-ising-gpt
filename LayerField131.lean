import EndpointCost131
import Place131

namespace LayerField131
open Sparse57 (Point)
open Incident102 (tip)
open CubicSupport131 EndpointCost131 Place131
open scoped BigOperators
noncomputable section

abbrev Site := ℤ × ℤ
def lift (z : ℤ) (p : Site) : Point := (p.1,p.2,z)
def proj (p : Point) : Site := (p.1,p.2.1)
def embed (z : ℤ) (t : Finset Site) := t.image (lift z)
theorem lift_inj (z : ℤ) : Function.Injective (lift z) := by
  intro p q h
  exact congrArg proj h
theorem embed_mem (z x y h : ℤ) (t : Finset Site) :
    (x,y,h)∈embed z t ↔ (x,y)∈t ∧ h=z := by
  simp only [embed,Finset.mem_image]
  constructor
  · rintro ⟨⟨u,v⟩,hp,eqn⟩
    obtain ⟨rfl,rfl,rfl⟩ : u=x ∧ v=y ∧ z=h := by simpa [lift] using eqn
    exact ⟨hp,rfl⟩
  · rintro ⟨hp,rfl⟩
    exact ⟨(x,y),hp,rfl⟩

/-- Every exposed planar nearest-neighbour edge is counted at its unique
occupied endpoint. -/
def exposed (t : Finset Site) (p : Site) : ℕ :=
  (if (p.1+1,p.2)∈t then 0 else 1)+(if (p.1-1,p.2)∈t then 0 else 1)+
  (if (p.1,p.2+1)∈t then 0 else 1)+(if (p.1,p.2-1)∈t then 0 else 1)
def per₂ (t : Finset Site) := ∑ p∈t,exposed t p

theorem perimeter (z : ℤ) (t : Finset Site) : per (embed z t)=per₂ t+2*t.card := by
  rw [cardinal,tally]
  change (∑ p∈t.image (lift z),_) = _
  rw [Finset.sum_image (fun _ _ _ _ h => lift_inj z h)]
  have local_eq (p : Site) :
      (∑ d : Fin 3,((if tip (lift z p,d)∈embed z t then 0 else 1)
        +(if back (lift z p) d∈embed z t then 0 else 1):ℕ))=exposed t p+2 := by
    rcases p with ⟨x,y⟩
    simp [Fin.sum_univ_succ,tip,back,lift,exposed,embed_mem]
    omega
  rw [Finset.sum_congr rfl (fun p _ => local_eq p),Finset.sum_add_distrib,Finset.sum_const]
  simp [per₂,Nat.mul_comm]

def rect (a b : ℕ) : Finset Site := Finset.Icc 1 (a:ℤ) ×ˢ Finset.Icc 1 (b:ℤ)
theorem brick_layer (a b : ℕ) : brick a b 1=embed 1 (rect a b) := by
  ext ⟨x,y,z⟩
  change (x,y,z)∈PhysicalSupport131.region (a+1) (b+1) 2 ↔ _
  rw [PhysicalSupport131.region_spec,embed_mem]
  simp only [rect,Finset.mem_product,Finset.mem_Icc,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  omega

theorem read_back (z : ℤ) (t : Finset Site) : (embed z t).image proj=t := by
  simp [embed,Finset.image_image,Function.comp_def,proj,lift]

theorem subsets (z : ℤ) (t : Finset Site) :
    (embed z t).powerset=t.powerset.image (embed z) := by
  ext s
  rw [Finset.mem_powerset,Finset.mem_image]
  constructor
  · intro sub
    refine ⟨s.image proj, Finset.mem_powerset.mpr ?_,?_⟩
    · intro p hp
      obtain ⟨⟨x,y,h⟩,hi,rfl⟩ := Finset.mem_image.mp hp
      exact ((embed_mem _ _ _ _ _).mp (sub hi)).1
    · ext p
      rcases p with ⟨x,y,h⟩
      rw [embed_mem]
      constructor
      · rintro ⟨hxy,rfl⟩
        obtain ⟨⟨u,v,k⟩,hm,eqn⟩ := Finset.mem_image.mp hxy
        obtain ⟨rfl,rfl⟩ : u=x ∧ v=y := by simpa [proj] using eqn
        have kh := ((embed_mem _ _ _ _ _).mp (sub hm)).2
        exact kh ▸ hm
      · intro hp
        exact ⟨Finset.mem_image_of_mem _ hp,((embed_mem _ _ _ _ _).mp (sub hp)).2⟩
  · rintro ⟨u,hu,rfl⟩
    exact Finset.image_subset_image (Finset.mem_powerset.mp hu)

def partition {R : Type*} [CommSemiring R] (w : R) (s : Finset Point) : R :=
  ∑ u∈s.powerset,w^(per u)

theorem weighted {R : Type*} [CommSemiring R] (w : R) (z : ℤ) (t : Finset Site) :
    partition w (embed z t)=∑ u∈t.powerset,w^(per₂ u)*w^(2*u.card) := by
  rw [partition,subsets,Finset.sum_image]
  · simp only [perimeter,pow_add]
  · intro u _ v _ eqn
    simpa only [read_back] using congrArg (fun s : Finset Point => s.image proj) eqn

theorem physical_partition (a b : ℕ) :
    Pressure131.Q (a+1) (b+1) 2 (RectGas130.inside (a+1) (b+1) 2) =
      ∑ u∈(rect a b).powerset,(PowerSeries.X:PowerSeries ℝ)^(per₂ u)*PowerSeries.X^(2*u.card) := by
  rw [←PhysicalSupport131.physical_Q]
  change partition _ (brick a b 1)=_
  rw [brick_layer,weighted]

theorem field_factor (K : ℝ) (n : ℕ) :
    Real.exp (-2*K)^(2*n)=Real.exp (-2*(2*K)*(n:ℝ)) := by
  rw [←Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem real_partition (K : ℝ) (a b : ℕ) :
    partition (Real.exp (-2*K)) (brick a b 1)=
      ∑ u∈(rect a b).powerset,Real.exp (-2*K)^(per₂ u)*Real.exp (-2*(2*K)*(u.card:ℝ)) := by
  rw [brick_layer,weighted]
  simp_rw [field_factor]

end
end LayerField131
