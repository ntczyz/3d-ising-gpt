import Fold164Path
open Finset Classical Fold160 Fold161 Fold162 Fold163
open scoped BigOperators
noncomputable section
namespace Fold164
variable {n : ℕ}

def total (p : ArrayC n) := ((closed (both p)).card : ℝ)

theorem total_eq (p : ArrayC n) :
    total p * 2^Fintype.card (Node n) = size p * (fixed (both p)).card := by
  have z : size p=2^(both p).card := by
    rw [←prod_const (s:=both p) (b:=(2:ℝ)),both,prod_filter]
    apply prod_congr rfl
    intro e _
    by_cases j : rich (p e)
    · rw [width,if_pos j]; unfold rich at j; rw [if_pos j]
    · rw [width,if_neg j]; unfold rich at j; rw [if_neg j]
  rw [z,total,Fold161.count,mul_comm]

theorem delta (n : ℕ) :
    (2:ℝ)^Fintype.card (Node (n+1))=2^Fintype.card (Node n)*2^Fintype.card (Node n) := by
  rw [←pow_add]
  simp only [Node,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_succ,two_mul,
    mul_two]

theorem account {p : ArrayC (n+1)} (o : oriented p) (h : positive p) (a : passes p)
    {S : Finset (Key n)} (j : S∈survivors p) :
    ((survivors p).card:ℝ) * saved p * total (child p S) = total p := by
  have t := lift j
  rw [idem o] at t
  have v := (mem_filter.mp t).2.1
  have b := size_ledger o h v
  have c := Fold163.count h a
  rw [←next_eq h v] at c
  rw [correspond,child,idem o]
  apply mul_right_cancel₀ (show (2:ℝ)^Fintype.card (Node (n+1))≠0 by positivity)
  conv_rhs => rw [total_eq,←b]
  rw [delta,←mul_assoc, mul_assoc _ (total _) _,total_eq]
  linear_combination saved p * size (adjust p (complete S)) * c

theorem zero (p : ArrayC 0) : total p=1 := by
  have w : closed (both p)={∅} := by
    ext T
    rw [closed,mem_filter,mem_powerset,mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      have g : strip T=∅ := by
        ext ⟨v,_|i⟩
        · simp [strip]
        · exact i.elim0
      rw [←redo T h,g]
      ext e
      simp [complete,mono]
    · rintro rfl
      exact ⟨empty_subset _,fun _ => by simp [mono]⟩
  rw [total,w,card_singleton,Nat.cast_one]

theorem telescope {n : ℕ} {p : ArrayC n} (o : oriented p) (h : positive p) (a : passes p)
    {z : ℝ} (e : trace n p z) : (leaves n p : ℝ) * z=total p := by
  induction n generalizing z with
  | zero =>
    rw [trace] at e
    rw [leaves,Nat.cast_one,e,one_mul,zero]
  | succ m ih =>
    rw [trace] at e
    obtain ⟨S,j,w,r,rfl⟩ := e
    have y := ih (children o S j) (nn_adjust (nn_merge h) _) (mem_filter.mp (lift j)).2 r
    rw [leaf_step h a j,Nat.cast_mul,←account o h a j,←y]
    ring

#print axioms total_eq
#print axioms account
#print axioms telescope
end Fold164
