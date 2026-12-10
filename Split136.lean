import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Split136

/-- Placements of a connected support of span s edges in a side of n sites. -/
def placements (n s : ℕ) : ℤ := (n-s : ℕ)

theorem first_difference (n s : ℕ) :
    placements (n+1) s - placements n s = if s ≤ n then 1 else 0 := by
  unfold placements
  split_ifs <;> omega

theorem second_difference (n s : ℕ) :
    placements (n+1) s - 2*placements n s + placements (n-1) s =
      if s=n then 1 else 0 := by
  unfold placements
  split_ifs <;> omega

/-- Summing this identity against symmetric weights lets the two rightmost
    summands be represented by just one orientation of the saturated axis. -/
theorem split_exchange {R : Type*} [CommRing R] (A B a b : R) :
    2*(A+B)*(a+b) = 2*A*a + (2*A+B)*b + B*(2*a+b) := by ring

theorem collapse_differences {R : Type*} [AddCommGroup R] (x y z : R) :
    (y-z)+(y-z)+(x-y-(y-z))=x-z := by abel

theorem distinct_axes {R : Type*} [CommRing R] (a b c d : R) :
    (a+b)*(c+d)=a*c+b*c+(a+b)*d := by ring

/-- Given the incoming edge, parity at consecutive row sites determines all
    horizontal edges on the open path. The last site also fixes its endpoint. -/
def rowBoundary (left : Bool) : List Bool → List Bool
  | [] => [left]
  | e :: es => xor left e :: rowBoundary e es

theorem rowBoundary_injective (left : Bool) (es fs : List Bool)
    (h : rowBoundary left es=rowBoundary left fs) : es=fs := by
  induction es generalizing left fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      cases fs <;> simp [rowBoundary] at h
  | cons e es ih =>
    cases fs with
    | nil =>
      cases es <;> simp [rowBoundary] at h
    | cons f fs =>
      change xor left e :: rowBoundary e es = xor left f :: rowBoundary f fs at h
      obtain ⟨hh,ht⟩ := List.cons.inj h
      have he : e=f := by
        cases left <;> cases e <;> cases f <;> simp_all
      subst f
      rw [ih e fs ht]

theorem saturated_ports (l : List ℕ) (pos : ∀ a ∈ l, 1 ≤ a)
    (budget : l.sum ≤ l.length) : ∀ a ∈ l, a=1 := by
  have lower : ∀ (xs : List ℕ), (∀ u ∈ xs, 1 ≤ u) → xs.length ≤ xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro h
      have ht := ih (fun v hv => h v (by simp [hv]))
      have ha := h a (by simp)
      simp only [List.length_cons,List.sum_cons]
      omega
  induction l with
  | nil => simp
  | cons u l ih =>
    have hu := pos u (by simp)
    have ht : ∀ a ∈ l, 1 ≤ a := fun a ha => pos a (by simp [ha])
    have hl := lower l ht
    simp only [List.sum_cons,List.length_cons] at budget
    have he : u=1 := by omega
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact h.trans he
    · exact ih ht (by omega) a h

#print axioms first_difference
#print axioms second_difference
#print axioms split_exchange
#print axioms collapse_differences
#print axioms distinct_axes
#print axioms rowBoundary_injective
#print axioms saturated_ports

/-- Arithmetic checks for the outputs of the separate finite-box computations. -/
theorem low355 : (-247133120224 + 2*83513718704 - 13926484584
    + 137028225600 - 2*33253935216 + 1718672872 : ℤ) = -21793139360 := by norm_num

theorem high355 : (522984993088 - 55471675584 - 129333984344
    + 6708675736 : ℤ) = 344888008896 := by norm_num

theorem low445 : (-440005722352 + 2*78953825972 - 47825212
    + 327103842848 - 2*44376636340 - 3221413936 : ℤ) = -47016739388 := by norm_num

theorem high445 : ((529863304960 - 107620481660)
    + (1086557648976 - 2*396317026064 + 50621105140)
    - (2099283496 - (-5085702880))
    - (50621105140 - 2*9035506192 - 1523564824) : ℤ) = 728576010980 := by norm_num

theorem separated : ((-21793139360 + 344888008896 : ℤ) = 323094869536) ∧
    ((-47016739388 + 728576010980 : ℤ) = 681559271592) ∧
    ((323094869536 + 681559271592 : ℤ) = 1004654141128) := by norm_num

theorem split266 :
    ((-317276152992 + 2*116777797688 - 18337031116
      + 80994654356 - 2*18760442612 - 2581060566 : ℤ) = -61164880166) ∧
    ((463930520248 - 85681558400 - 51877687390 + 3942766326 : ℤ) = 330314040784) ∧
    ((-61164880166 + 330314040784 : ℤ) = 269149160618) := by norm_num

#print axioms low355
#print axioms high355
#print axioms low445
#print axioms high445
#print axioms separated
#print axioms split266
end Split136
