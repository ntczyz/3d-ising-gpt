import Channel154Mixed
import Corner155Principal

open Mirror150 Finset Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Channel154.Mixed.End
variable {X J Y : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    [Fintype Y]
variable {W : Sq X} {P : Y → X → ℝ} {U : X → Prop}
local notation "Family" => Y → List X → ℝ

def net (W : Sq X) (A B : X → Sq J) (n : ℕ) (b : X → ℝ) :=
  train W A B n b

def fit (W : Sq X) (A B : X → Sq J) (P : Y → X → ℝ) (n : ℕ) (c : Family) :=
  ∑ s,∑ d∈range n,poly A (c s) (d+1) * net W A B (n-1-d) (P s)

def gap (W : Sq X) (A B : X → Sq J) (P : Y → X → ℝ) (n : ℕ)
    (b : X → ℝ) (c : Family) := net W A B n b - fit W A B P n c

theorem net_advance (W : Sq X) (A B : X → Sq J) (P : Y → X → ℝ)
    (n : ℕ) (b : X → ℝ) (c : Family) (j : X) :
    net W A B n (advance W P b c j) =
      b j • walk W A B (n+1) j - ∑ s,c s [j] • net W A B n (P s) := by
  simp only [net,train,advance,walk,sub_smul,Finset.sum_smul,Finset.smul_sum,smul_smul,
    sum_sub_distrib]
  congr 1
  rw [sum_comm]

theorem fit_step (W : Sq X) (A B : X → Sq J) (P : Y → X → ℝ)
    (n : ℕ) (c : Family) :
    fit W A B P (n+1) c =
      ∑ i,A i * ((∑ s,c s [i] • net W A B n (P s)) + fit W A B P n (trim c i)) := by
  have each (s : Y) : ∑ d∈range (n+1),poly A (c s) (d+1) * net W A B (n+1-1-d) (P s) =
      ∑ i,A i*(c s [i] • net W A B n (P s) +
        ∑ d∈range n,poly A (trim c i s) (d+1) * net W A B (n-1-d) (P s)) := by
    rw [sum_range_succ',add_comm]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,poly_step A (c s),Finset.sum_mul,
      mul_assoc,mul_add,sum_add_distrib,Finset.mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp [poly,word,shift]
    · rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [show n-(j+1)=n-1-j by omega]
      rfl
  rw [fit]
  simp only [each]
  rw [sum_comm]
  simp only [←Finset.mul_sum,sum_add_distrib,fit]

theorem gap_step (W : Sq X) (A B : X → Sq J) (P : Y → X → ℝ)
    (n : ℕ) (b : X → ℝ) (c : Family) :
    gap W A B P (n+1) b c =
      ∑ j,A j * gap W A B P n (advance W P b c j) (trim c j) := by
  rw [gap,net,train,fit_step,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [gap,net_advance,←Matrix.mul_smul,←mul_sub,sub_add_eq_sub_sub]

theorem expanded (W : Sq X) (A B : X → Sq J) (P : Y → X → ℝ)
    (n : ℕ) (b : X → ℝ) (c : Family) :
    gap W A B P n b c = ∑ w,coefficient W P n b c w • (word A (n+1) w * B (w (Fin.last n))) := by
  induction n generalizing b c with
  | zero =>
    rw [sum_cons]
    simp [gap,fit,net,train,walk,coefficient,word,show Fin.last 0=0 from rfl]
  | succ n ih =>
    rw [gap_step,sum_cons]
    simp only [ih,word,coefficient,Fin.cons_zero,Fin.tail_cons,Finset.mul_sum,Matrix.mul_smul,
      show Fin.last (n+1)=(Fin.last n).succ from rfl,Fin.cons_succ,mul_assoc]

#print axioms fit_step
#print axioms expanded
end Channel154.Mixed.End
