import Speed178Terminal
namespace Speed178
open Finset
open scoped BigOperators
noncomputable section
variable {E : Type} [DecidableEq E]
def toggle (P A : Finset E) := (P \ A) ∪ (A \ P)

theorem twice (P A : Finset E) : toggle P (toggle P A) = A := by
  ext i
  by_cases h : i ∈ P <;> simp [toggle,h]

def mass (t : ℝ) (D : Finset (Finset E)) := ∑ A ∈ D, t^A.card

theorem mass_one {t : ℝ} (p : 0<t) {D : Finset (Finset E)} (empty : ∅ ∈ D) :
    1 ≤ mass t D := by
  have e : t^(∅ : Finset E).card ≤ mass t D :=
    single_le_sum (f := fun A : Finset E => t^A.card) (by intros; positivity) empty
  simpa using e

theorem path_bound {t : ℝ} (p : 0<t) (h : t≤1) (P : Finset E)
    {D O : Finset (Finset E)} (empty : ∅ ∈ D)
    (parity : ∀ A ∈ D, toggle P A ∈ O) :
    t^P.card ≤ mass t O / mass t D := by
  have q := mass_one p empty
  rw [le_div_iff (by linarith : 0<mass t D)]
  have inj : Function.Injective (toggle P) := fun a b eq => by
    simpa only [twice] using congrArg (toggle P) eq
  have sub : D.image (toggle P) ⊆ O := by
    intro A ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
    exact parity B hB
  calc
    _ = ∑ A ∈ D, t^(P.card+A.card) := by simp [mass,mul_sum,pow_add]
    _ ≤ ∑ A ∈ D, t^(toggle P A).card := by
      apply sum_le_sum
      intro A _
      apply pow_le_pow_of_le_one p.le h
      exact (card_union_le _ _).trans (Nat.add_le_add
        (card_le_card (sdiff_subset _ _)) (card_le_card (sdiff_subset _ _)))
    _ = mass t (D.image (toggle P)) := by
      rw [mass,sum_image (fun _ _ _ _ e => inj e)]
    _ ≤ mass t O := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)

theorem count_bound {t : ℝ} (p : 0<t) (h : t≤1) (P : Finset E)
    {D O : Finset (Finset E)} (empty : ∅ ∈ D)
    (minimal : ∀ A ∈ O, P.card ≤ A.card) :
    mass t O / mass t D ≤ (O.card:ℝ)*t^P.card := by
  have q := mass_one p empty
  rw [div_le_iff (by linarith : 0<mass t D)]
  calc
    _ ≤ ∑ _A ∈ O, t^P.card :=
      sum_le_sum (fun A hA => pow_le_pow_of_le_one p.le h (minimal A hA))
    _ = (O.card:ℝ)*t^P.card := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) q

theorem finite_graph {t : ℝ} {b : ℕ} (p : 0<t) (h : t≤1/4) (hb : 8≤b)
    (P : Finset E) (np : 1≤P.card) {D O : Finset (Finset E)} (empty : ∅ ∈ D)
    (parity : ∀ A ∈ D, toggle P A ∈ O) (minimal : ∀ A ∈ O, P.card ≤ A.card)
    (tiny : (O.card:ℝ)*t < (1/2:ℝ)^b) : ¬ overlap t (mass t O / mass t D) b := by
  have h1 : t≤1 := by linarith
  have s := path_bound p h1 P empty parity
  have m := count_bound p h1 P empty minimal
  have k : mass t O / mass t D ≤ 1/4 := by
    have l : t^P.card ≤ t := by simpa using pow_le_pow_of_le_one p.le h1 np
    have w := pow_le_pow_of_le_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
      (show 2≤b by omega)
    exact m.trans ((mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)).trans
      (tiny.le.trans (by linarith)))
  exact no_block p h ((pow_pos p _).trans_le s) k (by omega) (Nat.cast_nonneg _) tiny s m

#print axioms twice
#print axioms path_bound
#print axioms count_bound
#print axioms finite_graph
end
end Speed178
