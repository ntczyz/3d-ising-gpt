import Fold161Reduce
open Finset Tile148 Classical Fold160
open scoped BigOperators
noncomputable section
namespace Fold161
variable {n : ℕ}

def back (e : Key n) : Key n :=
  match e.2 with
  | none => e
  | some i => (toggle i e.1,some i)

def ahead (e : Key n) : Bool :=
  match e.2 with
  | none => true
  | some i => !(e.1 i)

theorem twice (i : Fin n) (v : Node n) : toggle i (toggle i v)=v := by
  funext j
  by_cases h : j=i <;> simp [toggle,h]

theorem inv (n : ℕ) : Function.Involutive (back (n:=n)) := by
  rintro ⟨j,_|i⟩ <;> simp [back,twice]

theorem same (e : Key n) (x : Config (Node n)) : read (back e) x = read e x := by
  obtain ⟨v,_|i⟩ := e <;> simp [back,Fold160.read,twice,mul_comm]

def forwardPart (p : ArrayC n) (e : Key n) := if ahead e then p e else (1,0)
def reversePart (p : ArrayC n) (e : Key n) := if ahead e then (1,0) else p e
def merge (p : ArrayC n) (e : Key n) := mul (forwardPart p e) (reversePart p (back e))

theorem direction (p : ArrayC n) (x : Config (Node n)) :
    factor read (merge p) x = factor read p x := by
  have h := Equiv.prod_comp (Equiv.ofBijective back (inv n).bijective)
    (fun e => Fold160.val (reversePart p e) (read e x))
  change (∏ e,Fold160.val (reversePart p (back e)) (read (back e) x))=_ at h
  simp only [same] at h
  rw [factor,factor]
  simp only [merge,val_mul _ _ (read_sq _ _),prod_mul_distrib]
  rw [h,←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  cases g : ahead e <;> simp [forwardPart,reversePart,g,Fold160.val]

theorem erased (p : ArrayC n) (v : Node n) (i : Fin n) (h : v i=true) :
    merge p (v,some i)=(1,0) := by
  simp [merge,forwardPart,reversePart,back,ahead,h,toggle,Fold160.mul]

theorem ordered (p : ArrayC (n+1)) (v : Node n) (i : Fin n)
    (h : (v,some i) ∈ support (merge p)) : v i=false := by
  by_contra z
  have d : v i=true := by cases w : v i <;> simp_all
  have f (b : Bool) : lower (merge p) b (v,some i)=(1,0) :=
    erased p (Fin.cons b v) i.succ (by simpa using d)
  exact (mem_filter.mp h).2 (by rw [f,f]; simp [live])

#print axioms direction
#print axioms ordered
end Fold161
