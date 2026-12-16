import Lower204

/- Plus exterior. Count broken bonds once per run of minus spins on each
   coordinate line, equivalently the incoming plus-to-minus bonds. -/
namespace Rim204
open Finset
open scoped BigOperators Classical
noncomputable section
variable {L b c : ℕ}

abbrev Plane (b c : ℕ) := Finset (Fin b × Fin c)
abbrev Box (L b c : ℕ) := Fin L → Plane b c

def starts {X Y : Type*} [DecidableEq Y] (T : Finset X) (line : X → Y)
    (pos : X → ℕ) : Finset X :=
  T.filter fun u => ∀ v ∈ T, line u = line v → pos u ≠ pos v + 1

theorem occupied {X Y : Type*} [DecidableEq Y] (T : Finset X) (line : X → Y)
    (pos : X → ℕ) : (T.image line).card ≤ (starts T line pos).card := by
  have sub : T.image line ⊆ (starts T line pos).image line := by
    intro t ht
    have nz : (T.filter (fun u => line u = t)).Nonempty := by
      obtain ⟨u,hu,eq⟩ := mem_image.mp ht
      exact ⟨u,mem_filter.mpr ⟨hu,eq⟩⟩
    obtain ⟨u,hu,lo⟩ := exists_min_image _ pos nz
    obtain ⟨ut,l⟩ := mem_filter.mp hu
    refine mem_image.mpr ⟨u,mem_filter.mpr ⟨ut,?_⟩,l⟩
    intro v hv e
    have := lo v (mem_filter.mpr ⟨hv,e.symm.trans l⟩)
    omega
  exact (card_le_card sub).trans card_image_le

def boundary (T : Plane b c) :=
  (starts T Prod.fst (fun u => u.2.val)).card +
  (starts T Prod.snd (fun u => u.1.val)).card

@[simp] lemma boundary_empty : boundary (∅ : Plane b c) = 0 := by
  simp [boundary,starts]

theorem slice_upper (T : Plane b c) : 4*T.card ≤ (boundary T)^2 := by
  have sub : T ⊆ (T.image Prod.fst) ×ˢ (T.image Prod.snd) := by
    intro u hu
    exact mem_product.mpr ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hu⟩
  have p := card_le_card sub
  rw [card_product] at p
  have le : (T.image Prod.fst).card + (T.image Prod.snd).card ≤ boundary T :=
    Nat.add_le_add (occupied T _ _) (occupied T _ _)
  refine le_trans ?_ (Nat.pow_le_pow_left le 2)
  nlinarith [sq_nonneg (((T.image Prod.fst).card:ℤ) - (T.image Prod.snd).card)]

lemma at_least_two {T : Plane b c} (h : T.Nonempty) : 2 ≤ boundary T := by
  have pos := card_pos.mpr h
  have hi := slice_upper T
  by_contra! small
  have u := Nat.pow_le_pow_left (show boundary T ≤ 1 by omega) 2
  norm_num at u
  omega

/-- Longitudinal broken bonds divided by two. A site starts a run on
    its column iff it is present but absent from the previous plane. -/
def previous (S : Box L b c) (i : Fin L) : Plane b c :=
  if hi : 0 < i.val then S ⟨i.val-1,by omega⟩ else ∅

def longitudinal (S : Box L b c) := ∑ i, (S i \ previous S i).card
def transverse (S : Box L b c) := ∑ i, boundary (S i)

def spike (i : Fin L) (T : Plane b c) : Box L b c :=
  fun j => if j = i then T else ∅

@[simp] lemma spike_self (i : Fin L) (T : Plane b c) : spike i T i = T := by
  simp [spike]

theorem spike_weight (i : Fin L) (T : Plane b c) :
    longitudinal (spike i T) = T.card ∧ transverse (spike i T) = boundary T := by
  have h : previous (spike i T) i = ∅ := by
    unfold previous
    split
    · rename_i hi
      rw [spike,if_neg]
      intro eq
      have same := congrArg Fin.val eq
      dsimp only at same
      omega
    · rfl
  constructor
  · rw [longitudinal,sum_eq_single_of_mem i (mem_univ _)]
    · simp [h]
    · intro j _ hj
      simp [spike,hj]
  · rw [transverse,sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j _ hj
      simp [spike,hj]

lemma slice_cap (S : Box L b c) (D : ℕ) (h : ∀ i, boundary (S i) ≤ D) :
    4*longitudinal S ≤ D*transverse S := by
  rw [longitudinal,transverse,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have s := slice_upper (S i)
  rw [sq] at s
  exact (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset _ _))).trans
    (s.trans (Nat.mul_le_mul_right _ (h i)))

theorem run_upper (S : Box L b c) :
    4*longitudinal S ≤ (transverse S)^2 := by
  rw [sq]
  apply slice_cap
  intro i
  exact single_le_sum (f := fun j => boundary (S j)) (fun _ _ => Nat.zero_le _) (mem_univ i)

#print axioms occupied
#print axioms slice_upper
#print axioms spike_weight
#print axioms run_upper
end
end Rim204
