import Fold164Canonical
open Finset Tile148 Classical Fold160 Fold161 Fold162 Fold163
open scoped BigOperators
noncomputable section
namespace Fold164
variable {n : ℕ}

def width (p : C) : ℝ := if rich p then 2 else 1
def size (p : ArrayC n) := ∏ e,width (p e)

def loss (p : ArrayC (n+1)) (v : Node n) : ℝ :=
  if rich (lower p false (v,none)) ∧ rich (lower p true (v,none)) ∧ rich (seam p false v)
    then 2 else 1

def saved (p : ArrayC (n+1)) := ∏ v,loss p v

theorem size_split {p : ArrayC (n+1)} (h : oriented p) :
    size p=size (lower p false)*size (lower p true)*∏ v,width (seam p false v) := by
  let q : ArrayC (n+1) := fun e => (width (p e),0)
  have k (v : Node n) : width (seam p true v)=1 := by simp [one_way h,width,rich]
  have w (v : Node n) :
      Fold163.mass (mul (seam q false v) (seam q true v))=width (seam p false v) := by
    rw [mass_mul]
    change (width (seam p false v)+0)*(width (seam p true v)+0)=_
    rw [k,_root_.add_zero,_root_.add_zero,mul_one]
  have s := M_split q
  simp only [w] at s
  simpa only [size,M,Fold163.mass,q,lower,_root_.add_zero] using s

theorem volume_slot {p : ArrayC (n+1)} (o : oriented p) (h : positive p)
    {S : Finset (Key n)} (v : intact (adjust p S)) (e : Key n) :
    copies (lower p false e) (lower p true e) * width (adjust p S e) *
      (match e.2 with | none => loss p e.1 | some _ => (1:ℝ)) =
    width (lower p false e) * width (lower p true e) *
      (match e.2 with | none => width (seam p false e.1) | some _ => (1:ℝ)) := by
  have z := congrArg (fun W => e ∈ W) (next_eq h v)
  simp only [both,nextBoth,mem_filter,mem_univ,true_and] at z
  change rich (adjust p S e) = ((rich (lower p false e) ∧ rich (lower p true e)) ∨
    rich (through p e)) at z
  simp only [width,copies,z]
  obtain ⟨i,_|j⟩ := e
  · have f : through p (i,none)=seam p false i := by
      simp [through,one_way o,Fold160.mul]
    rw [f]
    by_cases a : rich (lower p false (i,none)) <;>
      by_cases b : rich (lower p true (i,none)) <;>
      by_cases c : rich (seam p false i) <;> norm_num [loss,a,b,c]
  · have f : ¬ rich (through p (i,some j)) := by simp [through,rich]
    by_cases a : rich (lower p false (i,some j)) <;>
      by_cases b : rich (lower p true (i,some j)) <;> norm_num [a,b,f]

theorem extra (f : Node n → ℝ) :
    (∏ e : Key n,match e.2 with | none => f e.1 | some _ => (1:ℝ))=∏ i,f i := by
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [Fintype.prod_option]
  simp

theorem size_ledger {p : ArrayC (n+1)} (o : oriented p) (h : positive p)
    {S : Finset (Key n)} (v : intact (adjust p S)) :
    scale p * size (adjust p S) * saved p = size p := by
  rw [size_split o,saved,←extra (loss p),←extra (fun i => width (seam p false i))]
  simp only [size,scale,←prod_mul_distrib]
  exact prod_congr rfl (fun e _ => volume_slot o h v e)

#print axioms size_split
#print axioms size_ledger
end Fold164
