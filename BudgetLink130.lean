import BernWall130
import DiskGas130

namespace BudgetLink130
open scoped BigOperators
open WallGas130
noncomputable section

variable {B F : Type} [DecidableEq B] [NormedField F]

-- In each Bernoulli experiment only the sites of the finite allowed set u are sampled.
private def clip (u p : Finset B) : Finset u := Finset.univ.filter (fun x => x.val ∈ p)
private def forget {u : Finset B} (P : Finset u) : Finset B := P.map (Function.Embedding.subtype _)

private theorem mem_clip {u p : Finset B} {x : u} : x∈clip u p ↔ x.val∈p := by
  simp [clip]

private theorem forget_clip {u p : Finset B} (h : p⊆u) : forget (clip u p)=p := by
  ext x
  simp only [forget,Finset.mem_map,mem_clip]
  change (∃ z : u, z.val∈p ∧ z.val=x) ↔ x∈p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  · intro hx
    exact ⟨⟨x,h hx⟩,hx,rfl⟩

private theorem card_clip {u p : Finset B} (h : p⊆u) : (clip u p).card=p.card := by
  calc
    _ = (forget (clip u p)).card := (Finset.card_map _).symm
    _ = p.card := congrArg Finset.card (forget_clip h)

private theorem conn_clip (G : Grid B) {u p : Finset B} (sub : p⊆u) {a : B} (ha : a∈u)
    (h : G.Connected a p) :
    BernWall130.Conn (fun x y : u => G.Touch x.val y.val) ⟨a,ha⟩ (clip u p) := by
  refine ⟨mem_clip.mpr h.1,?_⟩
  rintro ⟨y,hy⟩ mem
  have path := h.2 y (mem_clip.mp mem)
  clear mem
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    exact .tail (ih (sub edge.1)) ⟨edge.2.2,mem_clip.mpr edge.2.1⟩

theorem budget (G : Grid B) (w : B → F) (bd : Finset B → Finset B → Finset B)
    (spec : ∀ u p y, y∈bd u p ↔ y∈u ∧ y∉p ∧ ∃ x∈p,G.Touch x y)
    (degree : ∀ u p,(bd u p).card≤12*p.card) (hw : ∀ b,‖w b‖≤(1/70:ℝ)) :
    DiskGas130.Budget G w (26/25) := by
  classical
  intro u a ha
  let S := G.Rooted u a
  let P : S → Finset B := fun p => p.val.val
  have sub (p : S) : P p ⊆ u := p.val.property.1
  let toLocal : S → Finset u := fun p => clip u (P p)
  let C : Finset (Finset u) := Finset.univ.image toLocal
  let rim : Finset u → Finset u := fun A => clip u (bd u (forget A))
  have rimeq (p : S) : rim (toLocal p)=clip u (bd u (P p)) := by
    dsimp [rim,toLocal]
    rw [forget_clip (sub p)]
  have bs (p : S) : bd u (P p) ⊆ u := fun y hy => ((spec _ _ y).1 hy).1
  have pc (p : S) : (toLocal p).card=(P p).card := card_clip (sub p)
  have bc (p : S) : (rim (toLocal p)).card=(bd u (P p)).card := by
    rw [rimeq,card_clip (bs p)]
  have inj : Function.Injective toLocal := by
    intro p q eqn
    have he : forget (clip u (P p))=forget (clip u (P q)) := congrArg forget eqn
    rw [forget_clip (sub p),forget_clip (sub q)] at he
    exact Subtype.ext (Subtype.ext he)
  have hb := BernWall130.budget (fun x y : u => G.Touch x.val y.val) ⟨a,ha⟩ C rim
    (by
      intro A hA
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hA
      exact conn_clip G (sub p) ha p.property)
    (by
      intro A hA
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hA
      intro x hx y adj ny
      rw [rimeq]
      exact mem_clip.mpr ((spec _ _ _).2 ⟨y.property,fun h => ny (mem_clip.mpr h),
        x.val,mem_clip.mp hx,adj⟩))
    (by
      intro A hA
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hA
      rw [rimeq]
      apply Finset.disjoint_left.mpr
      intro y hx hy
      exact ((spec _ _ y.val).1 (mem_clip.mp hy)).2.1 (mem_clip.mp hx))
    (by
      intro A hA
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hA
      rw [bc,pc]
      exact degree _ _)
  dsimp only [C] at hb
  rw [Finset.sum_image (fun _ _ _ _ h => inj h)] at hb
  refine le_trans (Finset.sum_le_sum ?_) hb
  intro p _
  rw [pc,bc]
  have partition : u \ G.far u (P p) = P p ∪ bd u (P p) := by
    ext y
    simp only [Finset.mem_sdiff,Finset.mem_union,G.in_far,spec]
    constructor
    · rintro ⟨hy,hn⟩
      by_cases hp : y∈P p
      · exact Or.inl hp
      · exact Or.inr ⟨hy,hp,by
          by_contra! bad
          exact hn ⟨hy,bad⟩⟩
    · rintro (hp|⟨hy,_,x,hx,ht⟩)
      · exact ⟨sub p hp,fun h => h.2 y hp (Or.inl rfl)⟩
      · exact ⟨hy,fun h => h.2 x hx ht⟩
  have disj : Disjoint (P p) (bd u (P p)) := by
    apply Finset.disjoint_left.mpr
    intro x h1 h2
    exact ((spec _ _ x).1 h2).2.1 h1
  have farSub : G.far u (P p) ⊆ u := fun _ h => (G.in_far.mp h).1
  have exponent := congrArg Finset.card partition
  rw [Finset.card_sdiff farSub,Finset.card_union_of_disjoint disj] at exponent
  change ‖∏ b ∈ P p,w b‖ * (26/25:ℝ)^(u.card-(G.far u (P p)).card) ≤ _
  rw [exponent,norm_prod]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∏ _ ∈ P p,(1/70:ℝ) :=
      Finset.prod_le_prod (fun b _ => norm_nonneg (w b)) (fun b _ => hw b)
    _ = _ := by simp

end
end BudgetLink130
