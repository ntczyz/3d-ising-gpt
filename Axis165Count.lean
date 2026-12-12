import Axis165Rank
open Fold160 Tile148 Finset Classical
noncomputable section
namespace Axis165
variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

/-- A component label is constant on edges; every compatible two-colouring
is constant on each fibre. -/
structure Labels (a b : E → V) (c : V → C) : Prop where
  onto : Function.Surjective c
  edge : ∀ e,c (a e)=c (b e)
  path : ∀ x : Config V,(∀ e,x (a e)=x (b e)) → ∀ u v,c u=c v → x u=x v

theorem colors {a b : E → V} {c : V → C} (l : Labels a b c) :
    (colorings a b).card=2^Fintype.card C := by
  let f : Config C → Config V := fun x => x ∘ c
  have i : Function.Injective f := by
    intro x y e
    funext k
    obtain ⟨u,rfl⟩ := l.onto k
    exact congrFun e u
  have g : colorings a b=univ.image f := by
    ext x
    rw [colorings,mem_filter,mem_image]
    constructor
    · rintro ⟨_,h⟩
      choose t ht using l.onto
      exact ⟨x ∘ t,mem_univ _,funext fun u => l.path x h (t (c u)) u (ht (c u))⟩
    · rintro ⟨y,_,rfl⟩
      exact ⟨mem_univ _,fun e => congrArg y (l.edge e)⟩
  rw [g,card_image_of_injective _ i,card_univ]
  simp [Config,Fintype.card_fun]

theorem sectors {a b : E → V × Bool} {c : V × Bool → C}
    (l : Labels a b c)
    (o : Labels (Prod.fst ∘ a) (Prod.fst ∘ b) (fun _ => ())) :
    (flags a b).card * 2^Fintype.card C = 2^(Fintype.card V+1) := by
  have e := exact_rank a b
  rw [colors l,colors o,Fintype.card_unit,pow_one] at e
  rw [e,pow_succ,mul_comm]

#print axioms colors
#print axioms sectors
end Axis165
