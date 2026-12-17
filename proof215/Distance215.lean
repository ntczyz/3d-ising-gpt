import Bond215
namespace Colors215
open Finset
noncomputable section
variable {V E : Type*}

theorem missed (a : V → ℕ) (H : Finset V) (i : V) (d : ℕ) (r : i∈H) (z : a i=0)
    (few : H.card < d+1) : ∃ j : ℕ, 0<j ∧ j≤d ∧ ∀ t∈H, a t ≠ j := by
  have h : ¬ range (d+1) ⊆ H.image a := by
    intro sub
    have t := (card_le_card sub).trans card_image_le
    rw [card_range] at t
    omega
  have w : ∃ j ∈ range (d+1), j ∉ H.image a := by
    by_contra! e
    exact h e
  obtain ⟨j,hj,g⟩ := w
  have u : ∀ t∈H, a t ≠ j := fun t ht e => g (mem_image.mpr ⟨t,ht,e⟩)
  exact ⟨j,by have := u i r;omega,by have := mem_range.mp hj;omega,u⟩

theorem tooShort [Fintype V] [DecidableEq V] (L R : E→V) (pins H : Finset V)
    (D : Finset E) (i : V) (a : V→ℕ) (d : ℕ)
    (r : i∈H) (z : a i=0) (p : ∀ t∈pins,d≤a t)
    (step : ∀ e∈D,L e∈H ∧ R e∈H ∧ a (L e)≤a (R e)+1 ∧ a (R e)≤a (L e)+1)
    (few : H.card < d+1) (x : ℝ) : cluster L R pins D i x=0 := by
  obtain ⟨j,jp,jd,g⟩ := missed a H i d r z few
  let c (t : V) := decide (j≤a t)
  apply no_route L R pins D i c _ _ x
  · constructor
    · intro t ht
      exact decide_eq_true (jd.trans (p t ht))
    · intro e he
      obtain ⟨l,b,u,v⟩ := step e he
      have hL := g _ l
      have hR := g _ b
      have eq : (j≤a (L e)) ↔ (j≤a (R e)) := by omega
      simp only [c,eq]
  · simp [c,z,jp.ne']

#print axioms missed
#print axioms tooShort
end
end Colors215
