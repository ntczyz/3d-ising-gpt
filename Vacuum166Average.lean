import Vacuum166Modes
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Vacuum166

def both (v : State Port) (f : Cube) : Cube := fun y => f y+f (xorState y v)
def test (t : ℝ) (x : State Port) : Cube := fun y => chi x y * walsh (cube t) y

def orbit (t : ℝ) (x : State Port) :=
  both all (both fz (both fy (both fx (test t x))))

theorem along (f : Cube) (v : State Port) : ∑ y,both v f y = 2 * ∑ y,f y := by
  have inv : Function.Involutive (fun y => xorState y v) := by
    intro x
    funext i
    simp only [xorState]
    cases x i <;> cases v i <;> rfl
  have d := Equiv.sum_comp (Equiv.ofBijective _ inv.bijective) f
  change (∑ y,f (xorState y v))=∑ y,f y at d
  simp only [both,sum_add_distrib,d,two_mul]

theorem first (t : ℝ) (x y : State Port) :
    both fx (test t x) y =
      chi x y * (gx t y + chi x fx * gx (-t) y) * gy t y * gz t y := by
  obtain ⟨a,b,c⟩ := alongX t y
  simp only [both,test,on_cube,chi_xor,a,b,c]
  ring

theorem second (t : ℝ) (x y : State Port) :
    both fy (both fx (test t x)) y =
      chi x y * (gx t y + chi x fx * gx (-t) y) *
        (gy t y + chi x fy * gy (-t) y) * gz t y := by
  obtain ⟨a,b,c⟩ := alongY t y
  rw [both,first,first,chi_xor,a,b,c,(alongY (-t) y).1]
  ring

theorem third (t : ℝ) (x y : State Port) :
    both fz (both fy (both fx (test t x))) y =
      chi x y * (gx t y + chi x fx * gx (-t) y) *
        (gy t y + chi x fy * gy (-t) y) * (gz t y + chi x fz * gz (-t) y) := by
  obtain ⟨a,b,c⟩ := alongZ t y
  rw [both,second,second,chi_xor,a,b,c,(alongZ (-t) y).1,(alongZ (-t) y).2.1]
  ring

theorem factor (t : ℝ) (x y : State Port) :
    orbit t x y =
      chi x y * (1+chi x all) * (gx t y + chi x fx * gx (-t) y) *
        (gy t y + chi x fy * gy (-t) y) * (gz t y + chi x fz * gz (-t) y) := by
  obtain ⟨a,b,c⟩ := alongAll t y
  obtain ⟨e,f,g⟩ := alongAll (-t) y
  rw [orbit,both,third,third,chi_xor,a,b,c,e,f,g]
  ring

#print axioms along
#print axioms factor
end Vacuum166



