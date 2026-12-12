import Mirror150Physical

open Mirror150 Tile148
namespace Fold151Rank
variable {I : Type*} [Fintype I] [DecidableEq I]

def rank : List I → Config I → ℕ
  | [], _ => 1
  | i::l, x => if pin i x then rank l x+1 else 1

theorem rank_positive (l : List I) (x : Config I) : 0 < rank l x := by
  cases l with
  | nil => exact Nat.one_pos
  | cons i l => rw [rank]; split <;> omega

theorem rank_upper (l : List I) (x : Config I) : rank l x ≤ l.length+1 := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => rw [rank,List.length_cons]; split <;> omega

#print axioms rank_positive
#print axioms rank_upper
end Fold151Rank
