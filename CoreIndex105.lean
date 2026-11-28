import CoreParity105
import CoreLimit105
namespace CoreIndex105
open CoreParity105 CoreGeometry105 BigOperators

noncomputable def numbering {N : ℕ} (S : Finset (Fin N)) : S ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe S)

abbrev Word (k : ℕ) := Finset (Fin k) × Finset (Fin k)
noncomputable def fill {N : ℕ} (S : Finset (Fin N)) (p : Word S.card) (i : Fin N) : Choice :=
  if hi : i∈S then
    some (decide (numbering S ⟨i,hi⟩ ∈ p.1),decide (numbering S ⟨i,hi⟩ ∈ p.2))
  else none

def support {N : ℕ} (f : Fin N → Choice) := Finset.univ.filter (fun i => f i ≠ none)

theorem support_fill {N : ℕ} (S : Finset (Fin N)) (p : Word S.card) :
    support (fill S p) = S := by
  ext i
  by_cases h : i∈S <;> simp [support,fill,h]

theorem inj_word {N : ℕ} (S : Finset (Fin N)) (p q : Word S.card) (h : fill S p=fill S q) :
    p=q := by
  have each (j : Fin S.card) := congrFun h ((numbering S).symm j).val
  simp [fill] at each
  apply Prod.ext
  · ext j
    exact (each j).1
  · ext j
    exact (each j).2

theorem count {d : ℕ} (f : Fin (d+1) → Choice) :
    (occupied d (schedule d f)).card=(support f).card := by
  have e : occupied d (schedule d f) = (support f).image Fin.val := by
    ext i
    by_cases hi : i<d+1
    · let j : Fin (d+1) := ⟨i,hi⟩
      have st : schedule d f (i+1)=schedule d f i+move (f j) := step d f j
      have eq : schedule d f i=schedule d f (i+1) ↔ f j=none := by
        rw [st]
        constructor
        · intro h
          apply move_injective
          change move (f j)=0
          exact (add_left_cancel (show schedule d f i+0=schedule d f i+move (f j) by simpa using h)).symm
        · intro h; simp [h,move]
      simp [occupied,hi,eq,support,j]
      constructor
      · exact fun h => ⟨j,h,rfl⟩
      · rintro ⟨a,ha,ea⟩
        have h : a=j := Fin.ext ea
        simpa [h] using ha
    · simp [occupied,hi,Finset.mem_image]
      intro a _ ha
      exact hi (ha ▸ a.isLt)
  rw [e,Finset.card_image_of_injective _ Fin.val_injective]

theorem endpoint {N : ℕ} (S : Finset (Fin N)) (p : Word S.card) :
    ∑ i, move (fill S p i) = Return100.endAt p.1 p.2 := by
  let g := fun j : Fin S.card => Return100.step (decide (j∈p.1)) (decide (j∈p.2))
  calc
    _ = ∑ i∈S, move (fill S p i) := (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by simp [fill,hi,move])).symm
    _ = ∑ i : S, move (fill S p i.val) := (Finset.sum_attach S _).symm
    _ = ∑ i : S, g (numbering S i) := Finset.sum_congr rfl (fun i _ => by simp [g,fill,move])
    _ = ∑ j, g j := Equiv.sum_comp _ _
    _ = _ := by
      unfold Return100.endAt
      apply Prod.ext
      · exact map_sum (AddMonoidHom.fst ℤ ℤ) g _
      · exact map_sum (AddMonoidHom.snd ℤ ℤ) g _

theorem length {d : ℕ} (S : Finset (Fin (d+1))) (p : Word S.card) :
    (core d (schedule d (fill S p))).card=d+S.card := by
  rw [cardinal,count,support_fill]

abbrev Index (N : ℕ) := (S : Finset (Fin N)) × Word S.card

def admissible (N : ℕ) : Finset (Index N) :=
  Finset.univ.sigma (fun S => Return100.returning S.card)

noncomputable def bonds (d : ℕ) (a : Index (d+1)) :=
  core d (schedule d (fill a.1 a.2))

theorem closes {N : ℕ} {a : Index N} (h : a∈admissible N) :
    ∑ i, move (fill a.1 a.2 i)=0 :=
  (endpoint _ _).trans (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2

theorem unique (d : ℕ) : Set.InjOn (bonds d) (admissible (d+1)) := by
  rintro ⟨S,p⟩ hp ⟨U,q⟩ hq eq
  have f := schedule_inj d (fill S p) (fill U q) ((closes hp).trans (closes hq).symm) eq
  have e : S=U := (support_fill S p).symm.trans ((congrArg support f).trans (support_fill U q))
  subst U
  rw [inj_word S p q f]

noncomputable def family (d : ℕ) := (admissible (d+1)).image (bonds d)

theorem weight (d : ℕ) (u : ℝ) :
    ∑ B∈family d,u^B.card = ∑ S : Finset (Fin (d+1)),
      ((Return100.returning S.card).card : ℝ) * u^(d+S.card) := by
  unfold family
  rw [Finset.sum_image (unique d),admissible, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro S _
  simp [bonds,length]

theorem total (d : ℕ) (u : ℝ) :
    ∑ B∈family d,u^B.card = u^d * CoreLimit105.core (d+1) u := by
  let N := d+1
  let f := fun k : ℕ => ((Return100.returning k).card:ℝ)*u^(d+k)
  have h := Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Fin N)))
  simp only [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [weight]
  change (∑ S : Finset (Fin N), f S.card)=_
  rw [h,CoreLimit105.core,tsum_eq_sum (s:=Finset.range (N+1))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,CoreLimit105.coeff,pow_add,N]
    ring
  · intro k hk
    have hk' : N<k := by simpa using hk
    simp [CoreLimit105.coeff,Nat.choose_eq_zero_of_lt hk',N] at *

end CoreIndex105








