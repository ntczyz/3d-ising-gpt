import Gate167Self
open Gate165 Vacuum166 Grid166 Grid167 Finset Classical
open scoped BigOperators
noncomputable section
namespace Phase167

def stripe (a b : Bool) : State Port := fun i => if fx i then b else a
def plate (a b c d : Bool) : State Port := fun i =>
  if fz i then (if fy i then d else c) else (if fy i then b else a)

theorem read_small : ∀ (a : Bool) (j : Port) (s : Bool),
    (false,s,false,false) = (xor a (fz j),fx j,fy j,fz j) →
      (a,j) = (false, if s then 1 else 0) := by decide

theorem tag_known (x : State Port) (s : Bool) (h : syndrome x=(false,s,false,false)) :
    tag x = (false,if s then 1 else 0) := by
  have g := code_value (tag x,Grid167.shift x)
  rw [write_back,h] at g
  exact read_small _ _ s g

theorem tag_stripe (a b : Bool) : tag (stripe a b)=(false,0) := by
  exact tag_known _ false (by cases a <;> cases b <;> rfl)

theorem tag_plate (a b c d : Bool) :
    tag (plate a b c d)=(false,if quad a b c d then 1 else 0) := by
  exact tag_known _ _ (by cases a <;> cases b <;> cases c <;> cases d <;> rfl)

theorem phaseA (u v a b c d : Bool) :
    chi (mask (tag (plate a b c d))) (stripe u v) =
      if quad a b c d then spin u * spin v else 1 := by
  rw [tag_plate,mask,chi_sym,two_char]
  cases quad a b c d
  · change spin u * spin u=1
    exact (sq (spin u)).symm.trans (spin_sq _)
  · rfl

theorem phaseB (u v a b c d : Bool) :
    chi (mask (tag (stripe u v))) (plate a b c d) = 1 := by
  rw [tag_stripe,mask,chi_sym,two_char]
  exact (sq _).symm.trans (spin_sq _)

#print axioms tag_stripe
#print axioms tag_plate
#print axioms phaseA
#print axioms phaseB
end Phase167

