import Transport223
set_option autoImplicit false
namespace Field223
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : Finset V} {J : V→V→ℝ}

theorem weaksupport (f : ∀i j,0≤J i j)
    (smaller : ∀R:Finset V,R ⊂ S→∀a b:V→ℝ, dominates R a b→Claims R J a b)
    (T : Finset V) (t : T⊆S) (h g : V→ℝ) (d : dominates S h g)
    (s : ∀ i∈S,i∉T→ h i=0) : Claims S J h g := by
  induction T using Finset.induction_on generalizing h g with
  | empty =>
    refine reflexive _ _ _ _ ?_
    intro i k
    have a := s i k (not_mem_empty _)
    have b := d i k
    rw [a] at b
    exact a.trans (abs_nonpos_iff.mp b).symm
  | @insert i T _ht ih =>
    have j := t (mem_insert_self i T)
    have er := not_mem_erase i S
    have e := insert_erase j
    have q := smaller (S.erase i) (erase_ssubset j)
    have Tsub := (subset_insert i T).trans t
    have D : dominates (S.erase i) h g := fun a k=> d _ (mem_erase.mp k).2
    have H : dominates (S.erase i) h h := fun a k=>le_of_eq
      (abs_of_nonneg (le_trans (abs_nonneg _) (D a k)))
    have Z : Claims S J (replaceAt i h 0) (replaceAt i g 0) := by
      refine ih Tsub _ _ ?_ ?_
      · intro a k
        by_cases u : a=i
        · simp [replaceAt,u]
        simpa only [replaceAt,if_neg u] using d a k
      · intro a k l
        by_cases u : a=i
        · simp [replaceAt,u]
        simp [replaceAt,u,s _ k (by simp [u,l])]
    rw [←e] at Z ⊢
    exact transport er (d i j) Z
      (q _ _ (inheritPin f (by norm_num) H i))
      (q _ _ (inheritPin f (by norm_num) D i))
      (q _ _ (inheritPin f (by norm_num) D i))

theorem fields (S : Finset V) (J : V→V→ℝ) (f : ∀i j, 0≤J i j)
    (h g : V→ℝ) (d : dominates S h g) : Claims S J h g := by
  revert h g
  refine Finset.strongInductionOn S ?_
  intro R ih h g d
  exact weaksupport f ih R (Subset.refl _) h g d (fun _ k l=> (l k).elim)

theorem signedField (S : Finset V) (J : V→V→ℝ) (h g : V→ℝ)
    (ferro : ∀i j, 0≤J i j) (dom : ∀i∈S, |g i|≤h i) :
    partition S J g ≤ partition S J h ∧ ∀ c,variance S J h c≤variance S J g c :=
  fields S J ferro h g dom

#print axioms weaksupport
#print axioms fields
#print axioms signedField
end Field223
