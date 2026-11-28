import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace Gaps99

-- Ordered occupied axial levels for the four (cyclically labelled) bonds
-- of one transverse square. Each gap crossed by 2 or 4 axial paths
-- has geometric weight A or B.
def around (a b c d t : Nat) : Nat :=
  [(a,b),(b,c),(c,d),(d,a)].countP (fun e => decide (e.1 ≤ t) != decide (e.2 ≤ t))

def profiles (p q : Nat) : Nat := Id.run do
  let mut total := 0
  for k in [1:5] do
    for a in [:k] do
      for b in [:k] do
        for c in [:k] do
          for d in [:k] do
            if (List.range k).all (fun n => [a,b,c,d].contains n) then
              let cuts := (List.range (k-1)).map (around a b c d)
              if cuts.count 2 == p && cuts.count 4 == q && p+q == k-1 then
                total := total+1
  return total

theorem square_profiles :
    (List.range 4).map (fun p => (List.range 4).map (profiles p)) =
    [[1,2,0,0],[12,8,0,0],[28,8,0,0],[16,0,0,0]] := by native_decide

theorem resummed {F : Type*} [Field F] (s A B W : F)
    (a : A*(1-s)=s) (b : B*(1-s^2)=s^2) (w : W*(1-s)=1+s) :
    (1+12*A+28*A^2+16*A^3+2*B+8*A*B+8*A^2*B+4*W^2*(A-B)) *
      ((1-s)^4*(1-s^2)) =
      (1+13*s+13*s^2+s^3)*((1-s)*(1-s^2)) := by
  linear_combination
    (12*(1-s)^3*(1-s^2) + 28*(A*(1-s)+s)*(1-s)^2*(1-s^2)
    + 16*((A*(1-s))^2+A*(1-s)*s+s^2)*(1-s)*(1-s^2)
    + 8*B*(1-s)^3*(1-s^2) + 8*B*(A*(1-s)+s)*(1-s)^2*(1-s^2)
    + 4*W^2*(1-s)^3*(1-s^2))*a +
    (2*(1-s)^4+8*s*(1-s)^3+8*s^2*(1-s)^2-4*W^2*(1-s)^4)*b +
    (4*(W*(1-s)+(1+s))*(s*(1-s)*(1-s^2)-s^2*(1-s)^2))*w
end Gaps99
