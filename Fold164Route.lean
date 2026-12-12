import Fold164Cap
open Finset Classical Fold160 Fold161 Fold162 Fold163 Bridge160
open scoped BigOperators
noncomputable section
namespace Fold164
variable {n : ℕ}

def direct (e : Key n) := if ahead e then e else back e

theorem collision {u v : Key n} (j : direct u=direct v) : u=v ∨ back u=v := by
  unfold direct at j
  split at j <;> split at j
  · exact .inl j
  · exact .inr (by rw [j,inv n v])
  · exact .inr j
  · exact .inl ((inv n).injective j)

theorem no_reverse {a b c : ℕ} {x y : Box a b c} (h : forward x y) : ¬forward y x := by
  intro w
  have k {v u : Box a b c} (g : forward v u) :
      v.1.val + v.2.1.val + v.2.2.val < u.1.val + u.2.1.val + u.2.2.val := by
    rcases g with ⟨e,f⟩|⟨e,f,l⟩|⟨e,f,l⟩
    · rw [f];omega
    · rw [f,l];omega
    · rw [f,l];omega
  exact (k h).not_le (k w).le

variable {a b c p q r : ℕ}
theorem route_inj (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) :
    Function.Injective (direct ∘ slot ha hb hc) := by
  intro e d z
  rcases collision z with t|t
  · exact slot_inj ha hb hc t
  have g := congrArg Prod.fst t
  change toggle (edgeBit ha hb hc e) (point p q r e.1.1) = point p q r d.1.1 at g
  rw [bit_spec ha hb hc e] at g
  have w := congrArg Prod.fst (show back (slot ha hb hc d)=slot ha hb hc e by
    rw [←t,inv])
  change toggle (edgeBit ha hb hc d) (point p q r d.1.1) = point p q r e.1.1 at w
  rw [bit_spec ha hb hc d] at w
  exact (no_reverse e.2 (by rw [point_inj ha hb hc g,←point_inj ha hb hc w]; exact d.2)).elim

theorem route_rich {P : ArrayC n} (h : positive P) (a : passes P) {e : Key n}
    (i : rich (P e)) : rich (merge P (direct e)) := by
  have z (u : Key n) : rich (merge P u) ↔
      rich (forwardPart P u) ∨ rich (reversePart P (back u)) := by
    apply rich_mul _ _ ((merged_pass h a).1 u)
    · rw [forwardPart]; split
      · exact h _
      · exact ⟨zero_le_one,le_rfl⟩
    · rw [reversePart]; split
      · exact ⟨zero_le_one,le_rfl⟩
      · exact h _
  rw [z,direct]
  split
  · rename_i f
    exact .inl (by rw [forwardPart,if_pos f];exact i)
  · rename_i f
    exact .inr (by rw [inv n,reversePart,if_neg f];exact i)

theorem full_size (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) {K : ℝ} (k : 0<K) :
    Fintype.card (Bond a b c) ≤ (both (merge (Fold160.init ha hb hc K))).card := by
  rw [←card_univ,←card_image_of_injective _ (route_inj ha hb hc)]
  apply card_le_card
  intro e j
  obtain ⟨d,_,rfl⟩ := mem_image.mp j
  refine mem_filter.mpr ⟨mem_univ _,route_rich (physical_nn ha hb hc k.le)
    (initial_pass ha hb hc k.le) ?_⟩
  have s : slot ha hb hc d ∈ both (Fold160.init ha hb hc K) := by
    rw [initial_shape ha hb hc k]
    exact mem_image_of_mem _ (mem_univ _)
  exact (mem_filter.mp s).2

#print axioms route_inj
#print axioms full_size
end Fold164
