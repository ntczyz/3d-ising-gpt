import ButterflyDigits131
import BrickTable131
import Mathlib.Data.Nat.Bits

namespace ButterflyGeometry131
open Butterfly131 ButterflyDigits131
open scoped BigOperators

def spin : (n : Nat) → State n → Nat → Bool
  | 0,_,_ => false
  | _+1,(s,_),0 => s
  | n+1,(_,t),i+1 => spin n t i

theorem encode (n : Nat) (s : State n) (i : Nat) : (number n s).testBit i=spin n s i := by
  induction n generalizing i with
  | zero => simp [number,spin,Nat.zero_testBit]
  | succ n ih =>
    rcases s with ⟨s,t⟩
    have bit : number (n+1) (s,t)=Nat.bit s (number n t) := by
      cases s <;> simp [number,Nat.bit_val,Nat.add_comm]
    cases i with
    | zero => rw [bit,Nat.testBit_bit_zero]; rfl
    | succ i => rw [bit,Nat.testBit_bit_succ,ih]; rfl

def toFun : (n : Nat) → State n → Fin n → Bool
  | 0,_,i => i.elim0
  | n+1,(s,t),i => Fin.cons (α:=fun _ : Fin (n+1) => Bool) s (toFun n t) i

def ofFun : (n : Nat) → (Fin n → Bool) → State n
  | 0,_ => ()
  | n+1,f => (f 0,ofFun n (Fin.tail f))

theorem coordinates (n : Nat) : Function.Bijective (toFun n) := by
  have a (m : Nat) (s : State m) : ofFun m (toFun m s)=s := by
    induction m with
    | zero => cases s; rfl
    | succ m ih => rcases s with ⟨s,t⟩; simp [toFun,ofFun,ih]
  have b (m : Nat) (f : Fin m → Bool) : toFun m (ofFun m f)=f := by
    induction m with
    | zero => funext i; exact i.elim0
    | succ m ih => simp [toFun,ofFun,ih]
  exact ⟨fun s t e => (a n s).symm.trans ((congrArg (ofFun n) e).trans (a n t)),
    fun f => ⟨ofFun n f,b n f⟩⟩

theorem hamming_spins (n : Nat) (s t : State n) :
    ham n s t=∑ i : Fin n,if toFun n s i=toFun n t i then 0 else 1 := by
  induction n with
  | zero => simp [ham]
  | succ n ih =>
    rcases s with ⟨s,u⟩
    rcases t with ⟨t,v⟩
    rw [Fin.sum_univ_succ]
    simp [ham,toFun,ih,add_comm]

-- These compare two different geometries of the very same box: the
-- perimeter of subsets of Z³ and the multiplicities in the layer energy list.
def SameHistogram (a b c : Nat) := ∀ k : Fin 49,
  BrickTable131.hist (BrickTable131.box a b c) k =
    (count k (energies (a-1) b c):Int)
instance (a b c : Nat) : Decidable (SameHistogram a b c) :=
  inferInstanceAs (Decidable (∀ k : Fin 49,BrickTable131.hist (BrickTable131.box a b c) k=(_ : Int)))

theorem cube_histogram : SameHistogram 2 2 2 := by native_decide
theorem brick_histograms : ∀ a b c : Fin 3, a.val+b.val+c.val≤2 →
    SameHistogram (a.val+1) (b.val+1) (c.val+1) := by
  have check : ∀ a b c : Fin 3, (if a.val+b.val+c.val≤2 then
      decide (SameHistogram (a.val+1) (b.val+1) (c.val+1)) else true)=true := by native_decide
  intro a b c h; simpa [h] using check a b c

end ButterflyGeometry131
