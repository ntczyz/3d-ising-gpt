import Shell184Cancel
namespace Shell184
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
variable (X : I → I → Prop) [∀ i d, Decidable (X i d)]
variable (V : I → I → I → I → ℤ) (A : I → I → ℤ) (h₀ h₁ : ℤ)

def rebate (i d k l : I) : ℤ :=
  if X i d then (if k=d then (if l=d then h₀ else h₁) else 0) else 0

def charge (i d k l : I) : ℤ :=
  if X i l then (if d=i ∨ d=l then 0 else (if k=d then 0 else h₁)) else 0

def retrace (i d k l : I) :=
  (if i=d then A k l else 0) + (if k=d then A i l else 0) -
  (if i=d ∧ k=d then A i l else 0)

def admissible (i d k l : I) : ℤ :=
  if X i d ∨ X i l ∨ i=d ∨ k=d then 0 else V i d k l

def normal (i d k l : I) : ℤ := if X i d then 0 else V i d k l

section
theorem cell (i d k l : I)
    (uniq : X i d → X i l → d=l) (ne : X i d → i ≠ d) (un : X i l → l=d → X i d)
    (p : i=d → V i d k l = A k l) (q : k=d → V i d k l = A i l)
    (r : X i d → k=d → V i d k l = if l=d then h₀ else h₁)
    (s : X i l → k≠d → V i d k l = h₁) :
    admissible X V i d k l =
    normal X V i d k l - retrace A i d k l + rebate X h₀ h₁ i d k l - charge X h₁ i d k l := by
  unfold admissible normal retrace rebate charge
  by_cases x : X i d
  · have h := ne x
    by_cases t : k=d
    · have z := (q t).symm.trans (r x t)
      simp [x,h,t,z]
    · by_cases y : X i l
      · have eq : d=l := uniq x y
        subst l
        simp [x,h,t]
      · simp [x,y,h,t]
  · by_cases b : i=d
    · subst i
      rw [p rfl]
      simp [x]
    by_cases c : k=d
    · rw [q c]
      simp [x,b,c]
    by_cases y : X i l
    · have hl : d≠l := fun e => x (un y e.symm)
      simp [x,y,b,c,hl,Ne.symm b,s y c]
    · simp [x,y,b,c]
end

theorem balance (i : I) (ne : ∀ d, X i d → i≠d) :
    (∑ d : I, ∑ k : I, ∑ l : I, rebate X h₀ h₁ i d k l) -
    (∑ d : I, ∑ k : I, ∑ l : I, charge X h₁ i d k l) =
    ∑ d : I, if X i d then h₀ + (3-(Fintype.card I:ℤ))*((Fintype.card I:ℤ)-1)*h₁ else 0 := by
  have swap : (∑ d : I, ∑ k : I, ∑ l : I, charge X h₁ i d k l) =
      ∑ l : I, ∑ d : I, ∑ k : I, charge X h₁ i d k l := by
    simp_rw [show ∀ d, (∑ k : I, ∑ l : I, charge X h₁ i d k l) =
      ∑ l : I, ∑ k : I, charge X h₁ i d k l from fun _ => sum_comm]
    rw [sum_comm]
  rw [swap,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  by_cases h : X i d
  · simp only [rebate,charge,if_pos h]
    rw [sum_comm (f := fun k l => if k=d then (if l=d then h₀ else h₁) else 0)]
    simp only [sum_ite_eq',mem_univ,if_true]
    simp_rw [show ∀ l : I, (∑ k : I, if l=i ∨ l=d then (0:ℤ) else if k=l then 0 else h₁) =
        if l=i ∨ l=d then 0 else (∑ k : I, if k=l then 0 else h₁) by
      intro l
      by_cases e : l=i ∨ l=d <;> simp [e]]
    exact residual i d (ne d h) h₀ h₁
  · simp [rebate,charge,h]

#print axioms cell
#print axioms balance
end Shell184
