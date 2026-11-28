import CubicMirror105
namespace CubicSquare105
open CubicMirror105 CoreBox105
open Sparse57 (Point)
open Incident102 (Edge tip sign)
open BigOperators
noncomputable section

def halfAddr {D : Finset Point} (v : Site D) (h : 0≤v.val.1) : Boundary D ⊕ Interior D :=
  if z : v.val.1=0 then Sum.inl ⟨v,z⟩ else Sum.inr ⟨v,by omega⟩

theorem half_loc {D : Finset Point} (v : Site D) (h : 0≤v.val.1) :
    locate D (Mirror105.left (halfAddr v h))=v := by unfold halfAddr; split_ifs <;> rfl

def halfA (D : Finset Point) (e : ↥(half D)) := halfAddr
  (⟨e.val.1,((induced_spec _ _).1 (Finset.mem_filter.mp e.property).1).1⟩ : Site D)
  (right_sites _ (Finset.mem_filter.mp e.property).2).1
def halfB (D : Finset Point) (e : ↥(half D)) := halfAddr
  (⟨tip e.val,((induced_spec _ _).1 (Finset.mem_filter.mp e.property).1).2⟩ : Site D)
  (right_sites _ (Finset.mem_filter.mp e.property).2).2
def wallA (D : Finset Point) (e : ↥(wall D)) : Boundary D :=
  ⟨⟨e.val.1,((induced_spec _ _).1 (Finset.mem_filter.mp e.property).1).1⟩,(wall_sites _ (Finset.mem_filter.mp e.property).2).1⟩
def wallB (D : Finset Point) (e : ↥(wall D)) : Boundary D :=
  ⟨⟨tip e.val,((induced_spec _ _).1 (Finset.mem_filter.mp e.property).1).2⟩,(wall_sites _ (Finset.mem_filter.mp e.property).2).2⟩

def extension (D : Finset Point) (x : Site D) (σ : Site D → Bool) (p : Point) := σ (retract (symmetric D) x p)
theorem hit {D : Finset Point} (x v : Site D) (σ : Site D → Bool) : extension D x σ v.val=σ v :=
  congrArg σ (Subtype.ext (inside x v.property))

theorem physical_energy (D : Finset Point) (x : Site D) (σ : Site D → Bool) :
    (∑ e∈induced (symmetric D),pair (extension D x σ) e) =
    Mirror105.layerEnergy Finset.univ (halfA D) (halfB D) Finset.univ (wallA D) (wallB D) (σ ∘ locate D) := by
  rw [energy_split]
  unfold Mirror105.layerEnergy Mirror105.energy
  congr 1
  · congr 1
    · rw [← Finset.sum_attach (half D) (pair (extension D x σ))]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Function.comp_apply,halfA,halfB,half_loc,pair]
      congr 2 <;> apply congrArg σ <;> apply Subtype.ext <;> apply inside <;> (try rw [invariant]) <;> first | exact ((induced_spec _ _).1 (Finset.mem_filter.mp e.property).1).1 | exact ((induced_spec _ _).1 (Finset.mem_filter.mp e.property).1).2
    · rw [← Finset.sum_attach (half D) (pair (extension D x σ ∘ reflect))]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Function.comp_apply,halfA,halfB,right_is_mirror,half_loc,pair]
      congr 2 <;> apply congrArg σ <;> apply Subtype.ext <;> apply inside <;> (try rw [invariant]) <;> first | exact ((induced_spec _ _).1 (Finset.mem_filter.mp e.property).1).1 | exact ((induced_spec _ _).1 (Finset.mem_filter.mp e.property).1).2
  · rw [← Finset.sum_attach (wall D) (pair (extension D x σ))]
    apply Finset.sum_congr rfl
    intro e _
    change sign (extension D x σ e.val.1)*sign (extension D x σ (tip e.val))=_
    congr 2 <;> apply congrArg σ <;> apply Subtype.ext <;> apply inside <;> (try rw [invariant]) <;> first | exact ((induced_spec _ _).1 (Finset.mem_filter.mp e.property).1).1 | exact ((induced_spec _ _).1 (Finset.mem_filter.mp e.property).1).2

theorem reflection_positive (D : Finset Point) (x : Site D) (K : ℝ)
    (A : ((Boundary D ⊕ Interior D) → Bool) → ℝ) :
    0≤ ∑ σ : Site D → Bool,A (σ ∘ locate D ∘ Mirror105.left)*A (σ ∘ locate D ∘ Mirror105.right)*
       Real.exp (K*∑ e∈induced (symmetric D),pair (extension D x σ) e) := by
  let eq := Equiv.arrowCongr (coords D) (Equiv.refl Bool)
  let t := fun η => A (η ∘ Mirror105.left)*A (η ∘ Mirror105.right)*
      Real.exp (K*Mirror105.layerEnergy Finset.univ (halfA D) (halfB D) Finset.univ (wallA D) (wallB D) η)
  simp_rw [physical_energy]
  change 0≤∑ σ,t (eq σ)
  rw [Equiv.sum_comp]
  exact Mirror105.positive _ _ _ _ _ _ _ _

end
end CubicSquare105




