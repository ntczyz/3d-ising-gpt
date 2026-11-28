import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset

namespace Conditional98
variable {R : Type*} [CommRing R]

-- Keep the even/odd parts without ever dividing by two. This works
-- before reduction modulo powers of two, including coefficientwise jets.
def parts : List R → R × R
  | [] => (1,0)
  | x :: xs =>
    let (e,o) := parts xs
    (e+x*o,o+x*e)

theorem spin_sum (xs : List R) :
    (parts xs).1+(parts xs).2=(xs.map (fun x => 1+x)).prod ∧
    (parts xs).1-(parts xs).2=(xs.map (fun x => 1-x)).prod := by
  induction xs with
  | nil => simp [parts]
  | cons x xs ih =>
    obtain ⟨hp,hm⟩ := ih
    simp only [List.map_cons,List.prod_cons,parts]
    rw [←hp,←hm]
    constructor <;> ring

end Conditional98
