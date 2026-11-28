import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace OrbitFour98

variable {X : Type*}

theorem free_sum (r : X → X) (w : X → ℤ) (order : ∀ x, r (r (r (r x))) = x)
    (inv : ∀ x, w (r x) = w x) (s : Finset X)
    (closed : ∀ x ∈ s, r x ∈ s) (free : ∀ x ∈ s, r (r x) ≠ x) :
    (4 : ℤ) ∣ ∑ x ∈ s, w x := by
  classical
  have inj : Function.Injective r := by
    intro x y h
    simpa only [order] using congrArg (fun z => r (r (r z))) h
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s = ∅
    · simp [empty]
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have h02 := (free x hx).symm
    have h01 : x ≠ r x := fun h => h02 (h.trans (congrArg r h))
    have h03 : x ≠ r (r (r x)) := by
      intro h
      apply h01
      simpa only [order] using (congrArg r h).symm
    have h12 : r x ≠ r (r x) := fun h => h01 (inj h)
    have h13 : r x ≠ r (r (r x)) := fun h => h02 (inj h)
    have h23 : r (r x) ≠ r (r (r x)) := fun h => h12 (inj h)
    let o : Finset X := {x,r x,r (r x),r (r (r x))}
    have contained : o ⊆ s := by
      intro z hz
      simp only [o,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with h|h|h|h <;> subst z
      · exact hx
      · exact closed x hx
      · exact closed _ (closed _ hx)
      · exact closed _ (closed _ (closed _ hx))
    have back : ∀ z, r z ∈ o → z ∈ o := by
      intro z hz
      simp only [o,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
      rcases hz with h|h|h|h
      · exact Or.inr (Or.inr (Or.inr (inj (h.trans (order x).symm))))
      · exact Or.inl (inj h)
      · exact Or.inr (Or.inl (inj h))
      · exact Or.inr (Or.inr (Or.inl (inj h)))
    have go : (4:ℤ) ∣ ∑ z ∈ s \ o, w z := by
      apply ih _ (Finset.sdiff_ssubset contained ⟨x,by simp [o]⟩)
      · intro z hz
        obtain ⟨hzs,hzo⟩ := Finset.mem_sdiff.mp hz
        exact Finset.mem_sdiff.mpr ⟨closed z hzs,fun h => hzo (back z h)⟩
      · intro z hz
        exact free z (Finset.mem_sdiff.mp hz).1
    have four : (4:ℤ) ∣ ∑ z ∈ o, w z := by
      refine ⟨w x,?_⟩
      simp [o,h01,h02,h03,h12,h13,h23,inv]
      ring
    rw [← Finset.sum_sdiff contained]
    exact dvd_add go four

theorem rotate_four [DecidableEq X] (s : Finset X) (r : X → X) (w : X → ℤ)
    (order : ∀ x, r (r (r (r x))) = x) (inv : ∀ x, w (r x) = w x)
    (closed : ∀ x ∈ s, r x ∈ s) :
    (4:ℤ) ∣ (∑ x ∈ s, w x) - ∑ x ∈ s.filter (fun x => r (r x) = x), w x := by
  let fixed := s.filter (fun x => r (r x) = x)
  have sub : fixed ⊆ s := Finset.filter_subset _ _
  change (4:ℤ) ∣ (∑ x ∈ s, w x) - ∑ x ∈ fixed, w x
  rw [← Finset.sum_sdiff_eq_sub sub]
  apply free_sum r w order inv
  · intro x hx
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨closed x hs,?_⟩
    intro h
    have he := (Finset.mem_filter.mp h).2
    have he' := congrArg r he
    apply hn
    apply Finset.mem_filter.mpr
    exact ⟨hs, (show x = r (r x) by simpa only [order] using he').symm⟩
  · intro x hx h
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hx
    exact hn (Finset.mem_filter.mpr ⟨hs,h⟩)
end OrbitFour98
