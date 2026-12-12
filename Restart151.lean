import Mirror150Support
import ReturnSpectral150

/-! Each prefix reduction is a new positive problem on the remaining subcube.
    Zero padding is kept in the original configuration space. -/
open Finset Mirror150 Tile148 Pauli149 Return150
open scoped Matrix BigOperators
noncomputable section
namespace Restart151
variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

structure Restricted (K : Sq J) (s : J → Bool) : Prop where
  symm : Kᵀ=K
  nn : Positive K
  support : Supported K s
  strict : ∀ i j, s i=true → s j=true → 0<K i j

theorem supported_pair {K : Sq J} {s : J → Bool} (h : Restricted K s) {o : J}
    (ok : s o=true) :
    ∃ (α : ℝ) (v : J → ℝ), 0<α ∧ (∀ i, 0≤v i) ∧ 0<v o ∧ K *ᵥ v=α • v := by
  let S := {i // s i=true}
  let M := fun i j : S => K i.val j.val
  have sy (i j : J) : K i j = K j i :=
    congrArg (fun A : Sq J => A j i) h.symm
  obtain ⟨α,w,ha,hw,_,eig⟩ := Perron150.positive_pair M
    (fun i j => sy _ _) (fun i j => h.strict _ _ i.property j.property) ⟨o,ok⟩
  let v := fun i => if a : s i=true then w ⟨i,a⟩ else (0:ℝ)
  refine ⟨α,v,ha,?_,by simpa only [v,dif_pos ok] using hw ⟨o,ok⟩,?_⟩
  · intro i
    dsimp [v]
    split
    · exact (hw _).le
    · exact le_rfl
  · funext i
    change ∑ j, K i j * v j = α * v i
    by_cases hi : s i=true
    · have e : ∑ j, K i j * v j = ∑ j : S, M ⟨i,hi⟩ j * w j := by
        rw [←Finset.sum_filter_of_ne (p:=fun j => s j=true) (by
          intro j _ nz
          by_contra ne
          exact nz (by simp [v,ne]))]
        rw [Finset.sum_subtype _ (p:=fun j => s j=true) (by simp)]
        apply sum_congr rfl
        intro j _
        simp [v,M,j.property]
      rw [e,eig]
      simp [v,hi]
    · have zero (j : J) : K i j=0 := (sy i j).trans
        (h.support _ _ (Bool.eq_false_of_not_eq_true hi))
      simp [zero,v,hi]

variable {K : Mat I} {s : Config I → Bool}
theorem restrict_more (h : Restricted K s) (p : Config I → Bool) {R : ℕ} (hr : 0<R) :
    Restricted (cut K p R) (fun x => s x && p x) := by
  have eq : cut K p R=Mirror150.trunc K p R := cut_sum _ _ _
  rw [eq]
  exact ⟨trunc_symmetric h.symm _ _,trunc_positive h.nn _ _,
    trunc_support h.support _ _,trunc_strict h.nn h.strict p hr⟩

theorem restart (h : Restricted K s) {R : ℕ} (hr : 0<R) (l : List I) :
    Restricted (process R K l) (passed s l) := by
  induction l generalizing K s with
  | nil => exact h
  | cons i _ ih => exact ih (restrict_more h (pin i) hr)

theorem process_append (A : Mat I) (R : ℕ) (l p : List I) :
    process R A (l++p) = process R (process R A l) p := by
  induction l generalizing A with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem stable_prefix {i : I} {c : ℝ} (h : Stable K (changeAt i) c) (R : ℕ)
    (l : List I) (fresh : i∉l) :
    Stable (process R K l) (changeAt i) c := by
  induction l generalizing K with
  | nil => exact h
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at fresh
    apply ih _ fresh.2
    rw [cut_sum]
    exact h.truncation (pin_other fresh.1) _

#print axioms supported_pair
#print axioms restart
#print axioms stable_prefix
end Restart151
