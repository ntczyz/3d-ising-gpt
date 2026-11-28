import LocalPhysical35
import Level36

namespace Physical37
open LocalPhysical35
open scoped BigOperators
-- Twice the increment of the selected-edge budget minus outgoing stubs:
-- on each sparse colour it can stay flat only with no current rung and empty cuts.
theorem step_height : ∀ i : Fin 4, ∀ r x y : Bool,
    let e:=localEdges i r x y
    2*e.fresh+two i=two e.out+(2*r.toNat+two e.out+two i) := by native_decide
theorem no_sparse_on_flat : ∀ i : Fin 4, ∀ r x y : Bool,
    let e:=localEdges i r x y
    (2*e.fresh+two i=two e.out) →
      (i.val=0 ∧ e.out=0 ∧ e.fresh=0 ∧ e.mask=0) := by native_decide
theorem xor_boundary : ∀ u v : Fin 4,
    (two (u.val ^^^ v.val))%2 = (two u+two v)%2 := by native_decide
theorem cut_parity : ∀ i : Fin 4, ∀ r x y : Bool,
    let e:=localEdges i r x y
    (two e.mask+two e.out)%2=two i%2 := by native_decide

-- With no sparse stubs and no dense excess, the two-colour rule here is taken
-- directly from the column's three physical edges, independently of the table.
def edge (cut : Nat) : List (Nat × Nat × Int) :=
  (choices (cut%4)).bind fun r =>
    (choices (cut/4)).filterMap fun b =>
       if r.excess=0 ∧ b.excess=0 ∧ r.mask=b.mask then
         some (r.out+4*b.out,two r.mask,(-1:Int)^(r.fresh+b.fresh))
       else none
def sumAt (s : List (Nat × Nat × Int)) (j h : Nat) :=
    (s.map (fun (b,k,c) => if b=j ∧ h=k then c else 0)).sum
theorem actual_stationary : [0,3,5,6,9,10,12,15].all (fun i =>
    (List.range 16).all (fun j => (List.range 3).all fun h =>
      sumAt (edge i) j h == sumAt (Level36.stationary i) j h)) = true := by native_decide

-- Equality of signed future signatures in the weighted-automaton reduction.
-- The transition hypothesis is checked by grouping edges by their next class.
theorem word_reduction {A B L R : Type*}
    (p : A → B) (s : L → (A → R) → A → R) (q : L → (B → R) → B → R)
    (finalA : A → R) (finalB : B → R) (fin : finalA=finalB ∘ p)
    (step : ∀ l f, s l (f ∘ p)=(q l f) ∘ p) (word : List L) :
    word.foldr s finalA=(word.foldr q finalB) ∘ p := by
  induction word with
  | nil => exact fin
  | cons l w ih => simp only [List.foldr_cons,ih]; exact step _ _

-- Eight-cut quartic characteristic relation gives a degree-three numerator
-- for every entry of (I-zT)^-1. This recurrence identity holds in any ring.
theorem tail_cancel {R : Type*} [Ring R] (a b c d : R) (f : Nat → R)
    (rec : ∀ n, f (n+4)=a*f (n+3)+b*f (n+2)+c*f (n+1)+d*f n) (n : Nat) :
    f (n+4)-a*f (n+3)-b*f (n+2)-c*f (n+1)-d*f n=0 := by rw [rec]; abel
end Physical37
