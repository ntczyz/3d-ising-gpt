import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
/-! A binary nearest-neighbour rule on an abelian group. Repeated squaring
cancels all off-diagonal walks, including for parallel periodic neighbours. -/
namespace Frobenius193
open Finset
open scoped BigOperators
abbrev F := ZMod 2
variable {A I : Type*} [AddCommGroup A] [DecidableEq I]

theorem vanish (b : F) : b+b=0 := by
  have h : (1:F)+1=0 := by decide
  rw [←two_mul,show (2:F)=0 by rw [←one_add_one_eq_two,h],zero_mul]

theorem diagonal (S : Finset I) (f : I → I → F) (hs : ∀ i j, f i j=f j i) :
    (∑ i∈S,∑ j∈S,f i j)=∑ i∈S,f i i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    simp_rw [sum_insert hi]
    rw [sum_add_distrib,ih]
    have e : (∑ j∈S,f j i)=∑ j∈S,f i j := by
      exact sum_congr rfl (fun j _ => hs j i)
    rw [e]
    have h := vanish (∑ j∈S,f i j)
    calc
      _ = f i i + (∑ j∈S,f j j) + ((∑ j∈S,f i j)+(∑ j∈S,f i j)) := by abel
      _ = _ := by rw [h,add_zero]

def apply (S : Finset I) (s : I → A) (x : A → F) (u : A) :=
    ∑ i∈S, x (u+s i)
def lift (T : (A → F) → A → F) : ℕ → (A → F) → A → F
  | 0 => T
  | r+1 => fun x => lift T r (lift T r x)

theorem square (S : Finset I) (s : I → A) (x : A → F) :
    apply S s (apply S s x)=apply S (fun i => s i+s i) x := by
  funext u
  unfold apply
  simp only [add_assoc]
  exact diagonal S (fun i j => x (u+(s i+s j))) (by intro i j; dsimp only; rw [add_comm (s i) (s j)])

theorem dyadic (S : Finset I) (s : I → A) (x : A → F) (r : ℕ) :
    lift (apply S s) r x=apply S (fun i => (2^r : ℕ) • s i) x := by
  induction r generalizing x with
  | zero => simp [lift]
  | succ r ih =>
    simp only [lift,ih,square]
    simp only [pow_succ,Nat.mul_two,add_smul]

theorem steps (T : (A → F) → A → F) (r : ℕ) : lift T r = T^[2^r] := by
  induction r with
  | zero => simp [lift]
  | succ r ih =>
    funext x
    rw [lift,ih,pow_succ,Nat.mul_two,Function.iterate_add_apply]

theorem pair_zero (S : Finset I) (s : I → A) (x : A → F) (r : ℕ)
    (h : ∀ i∈S, (2^(r+1) : ℕ) • s i=0) :
    let U := S ×ˢ (univ : Finset Bool)
    let d := fun p : I × Bool => if p.2 then s p.1 else -s p.1
    (apply U d)^[2^r] x=0 := by
  dsimp only
  rw [←steps,dyadic]
  funext u
  unfold apply
  rw [sum_product]
  apply sum_eq_zero
  intro i hi
  have v := h i hi
  rw [pow_succ,Nat.mul_two,add_smul] at v
  have e : -((2^r:ℕ) • s i)=(2^r:ℕ) • s i := neg_eq_of_add_eq_zero_left v
  rw [show (univ:Finset Bool)={true,false} by decide]
  have h2 : (2 : F)=0 := by decide
  simp [smul_neg,e,h2]

#print axioms vanish
#print axioms diagonal
#print axioms square
#print axioms dyadic
#print axioms steps
#print axioms pair_zero
end Frobenius193
