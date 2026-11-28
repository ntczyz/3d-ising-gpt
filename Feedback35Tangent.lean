import Feedback35
namespace Feedback35Tangent
open LadderBands34
structure State where
  v : Three
  d : Three
def update (x : ℝ) (s : State) : State :=
 let v:=s.v
 let w:=s.d
 let a:=advance x w
 ⟨advance x v, ⟨a.a+2*x*v.a+12*x*(x+2)*v.b-4*x*v.c,a.b+(3*x+1)*v.b,a.c⟩⟩
def initialState : State := ⟨initial,⟨0,0,0⟩⟩
def readout (x : ℝ) (n : ℕ) := (((update x)^[n]) initialState).d.a
def defect (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
 f (n+3)-(1+2*x)*f (n+2)-(x+2*x^2)*f (n+1)+x^3*f n
theorem forced (x : ℝ) (n : ℕ) : defect x (readout x) n =
 (5*x+1)*weights x (n+2)+(7*x^2+16*x-1)*weights x (n+1)+3*x^2*(1-x)*weights x n := by
  have hv : ∀ i : ℕ, (((update x)^[i]) initialState).v=(advance x)^[i] initial := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply',update,ih]
  simp only [defect,readout,weights,Function.iterate_succ_apply',update]
  rw [hv n]
  simp only [advance]
  ring
theorem squared (x : ℝ) (n : ℕ) : defect x (defect x (readout x)) n=0 := by
  unfold defect
  -- apply the local, constant update six times and compare the resulting polynomial
  simp only [readout, Nat.add_assoc, Function.iterate_succ_apply', update, advance]
  ring
theorem seed (x : ℝ) : readout x 0=0 ∧ readout x 1=2*x ∧ readout x 2=24*x+16*x^2 := by
  simp only [readout,Function.iterate_succ_apply',Function.iterate_zero_apply,update,initialState,initial,advance]
  constructor
  · trivial
  constructor <;> ring
-- The rank-six lower bound for this candidate, without invoking an eigenvalue decomposition.
def det : Nat → List Nat → (Nat → Nat → Int) → Nat → Int
 | 0, _, _, _ => 1
 | n+1, cs, f, r => (cs.enum.map fun (i,j) =>
    (-1)^i*f r j*det n (cs.erase j) f (r+1)).sum
def values : Nat → Int
 | 0 => 0
 | 1 => 2
 | 2 => 40
 | 3 => 224
 | 4 => 1180
 | 5 => 5602
 | n+6 => 6*values (n+5)-3*values (n+4)-20*values (n+3)-3*values (n+2)+6*values (n+1)-values n
theorem hankel_six :
 det 6 (List.range 6) (fun i j => values (1+i+j)) 0 = -4498653184 := by native_decide
-- Together with seed and squared these fix the complete scalar width sequence.
theorem seeds_three_to_five (x : ℝ) :
    readout x 3=48*x+116*x^2+60*x^3 ∧
    readout x 4=72*x+356*x^2+532*x^3+220*x^4 ∧
    readout x 5=96*x+740*x^2+1970*x^3+2076*x^4+720*x^5 := by
  simp only [readout,Function.iterate_succ_apply',Function.iterate_zero_apply,update,initialState,initial,advance]
  constructor
  · ring
  constructor <;> ring
end Feedback35Tangent


