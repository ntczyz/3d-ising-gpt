import Pauli149Update
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem toggle_in (S B : Finset I) (h : S ⊆ B) (i : I) (hi : i ∈ B) :
    toggle S i ⊆ B := by
  unfold toggle
  split
  · exact (erase_subset _ _).trans h
  · exact insert_subset hi h

theorem fire_in (S B : Finset I) (h : S ⊆ B) (E : List (I × I))
    (inside : ∀ e ∈ E, e.1 ∈ B ∧ e.2 ∈ B) : fire S E ⊆ B := by
  induction E generalizing S with
  | nil => exact h
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    obtain ⟨hi,hj⟩ := inside (i,j) (by simp)
    exact ih _ (toggle_in _ _ (toggle_in _ _ h i hi) j hj) (fun e he => inside e (by simp [he]))

def grows (E : Finset (I × I)) (C : ℕ → Finset I) : Prop :=
  ∀ r, ∀ e ∈ E, (e.1 ∈ C r ∨ e.2 ∈ C r) → e.1 ∈ C (r+1) ∧ e.2 ∈ C (r+1)

def board (E : Finset (I × I)) (x : Config I) (B : Finset I) : Prop :=
  ∀ e ∈ E, e.1 ∈ B → e.2 ∈ B → pair x e = -1

theorem localized (E : Finset (I × I)) (x : Config I) (C : ℕ → Finset I)
    (mono : Monotone C) (gr : grows E C) (r n : ℕ)
    (S : Finset I) (F : Config I) (hs : S ⊆ C r) (hf : ∀ i, F i → i ∈ C r)
    (ch : board E x (C (r+n))) : ready E x n S F := by
  induction n generalizing r S F with
  | zero => trivial
  | succ n ih =>
    have reach (G : Finset I) (hg : G ∈ S.powerset) (i : I) (hi : turn F G i) :
        i ∈ C r := by
      by_cases h : i ∈ G
      · exact hs (mem_powerset.mp hg h)
      · rw [turn, if_neg h] at hi
        exact hf i hi
    have expand (G : Finset I) (hg : G ∈ S.powerset) (e : I × I)
        (he : e ∈ cut (turn F G) E) : e.1 ∈ C (r+1) ∧ e.2 ∈ C (r+1) := by
      obtain ⟨he,hn⟩ := mem_filter.mp he
      apply gr r e he
      by_cases h : turn F G e.1
      · exact Or.inl (reach G hg _ h)
      · apply Or.inr
        apply reach G hg
        cases ha : turn F G e.1 <;> cases hb : turn F G e.2 <;> simp [ha,hb] at h hn ⊢
    rw [ready]
    constructor
    · intro G hg e he
      obtain ⟨a,b⟩ := expand G hg e he
      exact ch e (mem_filter.mp he).1 (mono (by omega : r+1 ≤ r+(n+1)) a)
        (mono (by omega : r+1 ≤ r+(n+1)) b)
    · intro G hg A ha
      apply ih (r+1)
      · exact fire_in S _ (hs.trans (mono (Nat.le_succ r))) A.toList
          (fun e he => expand G hg e (mem_powerset.mp ha (mem_toList.mp he)))
      · exact fun i hi => mono (Nat.le_succ r) (reach G hg i hi)
      · rw [show r+1+n=r+(n+1) by omega]
        exact ch

-- A single admissible path, with counts of stays, site flips and chosen edges.
inductive Route (E : Finset (I × I)) :
    ℕ → Finset I → Config I → ℕ → ℕ → ℕ → Config I → Prop
  | stop (S : Finset I) (F : Config I) : Route E 0 S F 0 0 0 F
  | step {n s g a : ℕ} {S G : Finset I} {A : Finset (I × I)} {F X : Config I}
      (hg : G ∈ S.powerset) (ha : A ∈ (cut (turn F G) E).powerset)
      (tail : Route E n (fire S A.toList) (turn F G) s g a X) :
      Route E (n+1) S F ((S \ G).card+s) (G.card+g) (A.card+a) X

def gain (t : ℝ) (s g a : ℕ) :=
    Witness148.stay t^s * Witness148.flip t^g * Witness148.edge t^a

theorem route_lower (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (x : Config I) (η : Config I → ℝ) (hη : ∀ y, 0 ≤ η y)
    {n s g a : ℕ} {S : Finset I} {F X : Config I} (path : Route E n S F s g a X)
    (ok : ready E x n S F) :
    gain t s g a * η (Tile148.flip X x) ≤ amp t E x η n S F := by
  induction path with
  | stop S F => simp [start,gain]
  | @step n s g a S G A F X hg ha _tail ih =>
    rw [ready] at ok
    rw [update t ht lt E x η n S F ok.1]
    have pos : ∀ G' ∈ S.powerset, ∀ A' ∈ (cut (turn F G') E).powerset,
        0 ≤ verticalWeight t S G' * charge t (cut (turn F G') E) A' *
          amp t E x η n (fire S A'.toList) (turn F G') := by
      intro G' hg' A' ha'
      exact mul_nonneg (weight_pos _ ht lt _ _ _ _).le
        (amp_nonneg _ ht lt _ _ _ hη n _ _ (ok.2 G' hg' A' ha'))
    refine le_trans ?_ (single_le_sum (fun G' hg' => sum_nonneg (pos G' hg')) hg)
    refine le_trans ?_ (single_le_sum (pos G hg) ha)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (ok.2 G hg A ha))
       (weight_pos t ht lt _ _ _ _).le)
    obtain ⟨hs,hb,hc,hd,_⟩ := Witness148.factors t ht lt
    have hpos := hη (Tile148.flip X x)
    unfold verticalWeight charge gain
    simp only [pow_add]
    refine le_trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow_of_one_le hc ((cut (turn F G) E) \ A).card)) ?_
    exact le_of_eq (by ring)

#print axioms localized
#print axioms route_lower
end
end Pauli149
