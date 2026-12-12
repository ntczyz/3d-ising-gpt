import Fold164GraySchedule
open Classical
noncomputable section
namespace Fold164.Gray
variable {n : ℕ}

def done (s : Stage (n+1)) :=
  Fin.last n ∈ s.a ∧ Fin.last n ∈ s.b ∧ Fin.last n ∈ s.c

theorem remain {s : Stage (n+1)} (e : done s) (m : Move (n+1)) :
    done (advance s m) := by
  cases m <;> simp [done,advance,e.1,e.2.1,e.2.2]

theorem zero_fee {s : Stage (n+1)} (e : done s) (m : Move (n+1)) :
    fee s m=0 := by
  cases m <;> simp [fee,charge,net,full_low s.a _ e.1,full_low s.b _ e.2.1,
    full_low s.c _ e.2.2]

theorem zero_tail {s : Stage (n+1)} (e : done s) (l : List (Move (n+1))) :
    cost s l=0 := by
  induction l generalizing s with
  | nil => rfl
  | cons m l ih => rw [cost,zero_fee e,ih (remain e _),add_zero,zero_div]

theorem attained (l : List (Move (n+1))) :
    1+cost (start (n+1))
      (.x (Fin.last n) :: .y (Fin.last n) :: .z (Fin.last n) :: l) = optimum (n+1) := by
  let a : Move (n+1) := .x (Fin.last n)
  let b : Move (n+1) := .y (Fin.last n)
  let c : Move (n+1) := .z (Fin.last n)
  let s := advance (start (n+1)) a
  let t := advance s b
  have d : done (advance t c) := by simp [done,advance,t,s,a,b,c]
  have eq (h : Option (Fin (n+1))) : load [Fin.last n] h = (0,side (n+1)) :=
    full_low _ _ (by simp)
  rw [cost,cost,cost,first,zero_tail d,optimum]
  simp only [fee,advance,start,charge,first_axis,fresh,eq,net]
  ring

#print axioms zero_tail
#print axioms attained
end Fold164.Gray
