import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.LinearCombination

namespace Transfer147

abbrev Site := ℤ × ℤ

def dirs : Finset Site := {(1,0), (-1,0), (0,1), (0,-1)}
def hood (r : Site) : Finset Site := dirs.image (r + ·)
def walks (r s : Site) := ((hood r ∩ hood s).erase 0)

theorem mem_hood (r s : Site) : s ∈ hood r ↔ s-r ∈ dirs := by
  constructor
  · rintro h
    rcases Finset.mem_image.mp h with ⟨a,ha,he⟩
    rw [← he]
    simpa using ha
  · intro h
    exact Finset.mem_image.mpr ⟨s-r,h,by abel⟩

theorem neg_dir (r : Site) : -r ∈ dirs ↔ r ∈ dirs := by
  rcases r with ⟨x,y⟩
  change (-x,-y) ∈ dirs ↔ (x,y) ∈ dirs
  simp only [dirs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem hood_card (r : Site) : (hood r).card=4 := by
  rw [hood, Finset.card_image_of_injective _ (add_right_injective r)]
  decide

def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

theorem erase_count {α : Type*} [DecidableEq α] (a : α) (f : Finset α) :
    ((f.erase a).card : ℤ)=(f.card : ℤ)-ind (a ∈ f) := by
  by_cases h : a ∈ f
  · have hc := Finset.card_erase_add_one h
    simp [ind,h]
    omega
  · simp [Finset.erase_eq_of_not_mem h,ind,h]

theorem retrace_degree (r : Site) : ((walks r r).card : ℤ)=4-ind (r ∈ dirs) := by
  simp only [walks, Finset.inter_self, erase_count, hood_card, mem_hood, zero_sub, neg_dir]
  rfl

theorem simultaneous_exclusion (r s : Site) :
    r+s ∈ walks r s ↔ r ∈ dirs ∧ s ∈ dirs ∧ s ≠ -r := by
  simp only [walks, Finset.mem_erase, Finset.mem_inter, mem_hood]
  have h₁ : r+s-r=s := by abel
  have h₂ : r+s-s=r := by abel
  rw [h₁,h₂]
  have he : r+s=0 ↔ s = -r := by
    constructor
    · intro h
      calc
        s = (r+s)-r := by abel
        _ = -r := by rw [h]; simp
    · rintro rfl
      simp
  tauto

/-- Two steps by one mark (2 choices, no retrace), or one by each mark
with both possible intermediate sites distinct from the collision site. -/
def directed (r s : Site) : ℤ :=
  (if r=s then 0 else 2*((walks r s).card : ℤ)) +
  (((walks r s).erase (r+s)).card : ℤ)

/-- The negative term is the direct even-current bridge between straight
neighbouring vertical strings, counted once per horizontal layer. -/
def physical (r s : Site) : ℤ := directed r s - ind (r=s ∧ r ∈ dirs)

theorem local_kernel (r s : Site) :
    physical r s = 3*((walks r s).card : ℤ) - 8*ind (r=s)
      + ind (r=s ∧ r ∈ dirs) - ind (r ∈ dirs ∧ s ∈ dirs)
      + ind (r ∈ dirs ∧ s ∈ dirs ∧ s = -r) := by
  simp only [physical,directed,erase_count,simultaneous_exclusion]
  by_cases h : r=s
  · subst s
    rw [retrace_degree]
    simp only [ind, if_pos rfl, true_and, and_self]
    split_ifs <;> first | omega | tauto
  · simp only [ind, if_neg h, h, false_and, if_false]
    split_ifs <;> first | omega | tauto

theorem nearest_input :
    (walks (1,0) (1,0)).card=3 ∧ directed (1,0) (1,0)=2 ∧ physical (1,0) (1,0)=1 := by
  decide

theorem all_heights (n : ℤ) :
    (n+1) + 6*n*(n+1) = (n+1)*(6*n+1) := by ring

/-- The shell correction has two nonzero channels, with eigenvalues -2 and 2.
The four arguments are the east, north, west, south components. -/
theorem shell_form (a b c d : ℚ) :
    a^2+b^2+c^2+d^2 + 2*a*c+2*b*d-(a+b+c+d)^2
    = ((a-b+c-d)^2-(a+b+c+d)^2)/2 := by ring

theorem first_resolvent (l h h₂ v : ℚ) :
    (l*h-1) - 1 + 3/4*(l^2*h₂-2*l*h+1) - 8*h₂ -
      l*(l*h₂-h) + v
    = (l/2)*h-5/4-(l^2/4+8)*h₂+v := by ring

-- Algebra of the rotated-walk coefficient proof for the (1,1) entry.
theorem diagonal_neighbor_series (m b c : ℚ)
    (h : (m+1)^2*c=16*(2*m+1)^2*b) :
    32*m*b = (m+1)*(64*(2*m+1)*b-32*b-2*(m+1)*c) := by
  linear_combination 2*h

#print axioms local_kernel
#print axioms nearest_input
#print axioms all_heights
#print axioms shell_form
#print axioms first_resolvent
#print axioms diagonal_neighbor_series
end Transfer147
