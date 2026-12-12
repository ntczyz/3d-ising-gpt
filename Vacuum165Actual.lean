import Vacuum165Read
open Finset Classical Gate165
noncomputable section
namespace Vacuum165

def pos0 {R : Type} [CommRing R] (t : R) := (1+t^2)^2 * ((1-t^2)^2 + 8*t^4)
def neg0 {R : Type} [CommRing R] (t : R) := (1-t^2)^2 * ((1+t^2)^2 + 4*t^4)
def pos29 {R : Type} [CommRing R] (t : R) := -2*t^3*(1-t^2)^3
def neg29 {R : Type} [CommRing R] (t : R) := 4*t^3*(1+t^2)^3

theorem unfold_gate (s t : ℝ) (x : State Port) :
    extension s t x =
      cut t x + s*t*(sign low x * cut t (jump 0 3 x)) +
      s*t*(sign high x * (cut t (jump 4 7 x) +
        s*t*(sign low x * cut t (jump 0 3 (jump 4 7 x))))) := by
  have h : sign low (jump 4 7 x)=sign low x := by
    rw [jump_sign,if_neg (by decide),if_neg (by decide)]
  unfold extension gate change
  change cut t x + s*t*(sign low x * cut t (jump 0 3 x)) +
    s*t*(sign high x * (cut t (jump 4 7 x) +
      s*t*(sign low (jump 4 7 x) * cut t (jump 0 3 (jump 4 7 x))))) = _
  rw [h]

theorem low_anchor : sign low anchor = -1 := by
  rw [anchor,jump_sign,if_neg (by decide),if_pos (by decide),jump_sign,if_pos (by decide),
    if_pos (by decide),sign_nil]

theorem high_anchor : sign high anchor = -1 := by
  rw [anchor,jump_sign,if_pos (by decide),if_neg (by decide),jump_sign,if_neg (by decide),
    if_neg (by decide),sign_nil]

theorem vac_plus (t : ℝ) : extension 1 t (nilState Port) = pos0 t := by
  rw [unfold_gate,sign_nil,sign_nil,cut0,cut9,cut144,cut153,pos0]
  ring

theorem vac_minus (t : ℝ) : extension (-1) t (nilState Port) = neg0 t := by
  rw [unfold_gate,sign_nil,sign_nil,cut0,cut9,cut144,cut153,neg0]
  ring

theorem pivot_plus (t : ℝ) : extension 1 t anchor = pos29 t := by
  rw [unfold_gate,low_anchor,high_anchor,cut29,cut20,cut141,cut132,pos29]
  ring

theorem pivot_minus (t : ℝ) : extension (-1) t anchor = neg29 t := by
  rw [unfold_gate,low_anchor,high_anchor,cut29,cut20,cut141,cut132,neg29]
  ring

#print axioms vac_plus
#print axioms vac_minus
#print axioms pivot_plus
#print axioms pivot_minus
end Vacuum165

