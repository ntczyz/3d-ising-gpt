import Gate166Closed
open Gate165 Vacuum166 Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid167
open Grid166
abbrev Shift := Bool × Bool × Bool × Bool
def good (x : State Port) := ∀ i : Face,chi (shape i) x=1

theorem description (x : State Port) :
    good x ↔ chi all x=1 ∧ chi fx x=1 ∧ chi fy x=1 ∧ chi fz x=1 := by
  constructor
  · exact fun h => ⟨h .whole,h .east,h .north,h .up⟩
  · rintro ⟨a,b,c,d⟩ i
    cases i
    · exact a
    · exact b
    · exact c
    · exact d

theorem move_term (s : State Port) (b : Bool) (y x : State Port) :
    chi (move s b y) x = chi y x * (if b then chi s x else 1) := by
  cases b
  · simp [move]
  · simp only [move,if_true]
    rw [chi_sym,chi_xor,chi_sym x y,chi_sym x s]

theorem move_all (r : Tag) (h : Shift) (x : State Port) :
    chi (code (r,h)) x = chi (mask r) x * (if h.1 then chi all x else 1) *
      (if h.2.1 then chi fz x else 1) * (if h.2.2.1 then chi fy x else 1) *
      (if h.2.2.2 then chi fx x else 1) := by
  simp only [code,move_term,mask]

theorem sum_test (r : Tag) (x : State Port) :
    ∑ h : Shift,chi (code (r,h)) x = if good x then 16*chi (mask r) x else 0 := by
  have w : ∑ h : Shift,chi (code (r,h)) x =
      chi (mask r) x * (1+chi all x) * (1+chi fz x) * (1+chi fy x) * (1+chi fx x) := by
    simp only [Shift,Fintype.sum_prod_type,Fintype.sum_bool,move_all,if_true,
      Bool.false_eq_true,if_false]
    ring
  rw [w,description]
  obtain ⟨a,e⟩ := sign_choice all x
  obtain ⟨b,f⟩ := sign_choice fx x
  obtain ⟨c,g⟩ := sign_choice fy x
  obtain ⟨d,h⟩ := sign_choice fz x
  rw [e,f,g,h]
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin]
  ring

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]
def lift (r : B → Tag) (h : B → Shift) : Messages B := fun b => code (r b,h b)

theorem lift_average (L : Layout B V) (r : B → Tag) (x : State V) :
    (∑ h : B → Shift,boundary L (lift r h) x) =
    if x ∈ kernel (record L) then 16^Fintype.card B * channel mask L r x else 0 := by
  have p : (∏ b,∑ h : Shift,chi (code (r b,h)) (x ∘ L b)) =
      ∑ h : B → Shift,boundary L (lift r h) x := by
    rw [prod_univ_sum]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext; simp
  rw [←p]
  simp only [sum_test]
  split
  · rename_i hx
    have a (b : B) : good (x ∘ L b) := fun i => (mem_filter.mp hx).2 (b,i)
    simp only [a,if_true,prod_mul_distrib,prod_const,card_univ,channel,boundary,
      Function.comp_apply]
  · rename_i hx
    have u : ¬∀ b,good (x ∘ L b) := fun k => hx (mem_filter.mpr
      ⟨mem_univ _,fun i => k i.1 i.2⟩)
    obtain ⟨b,v⟩ := not_forall.mp u
    exact prod_eq_zero (mem_univ b) (if_neg v)

#print axioms sum_test
#print axioms lift_average
end Grid167
