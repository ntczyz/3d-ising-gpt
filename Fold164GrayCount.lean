import Fold164GrayProject
open Fold160 Finset Classical
open scoped BigOperators
noncomputable section
namespace Fold164.Gray
variable {n : ℕ}

def stop : List (Fin n) → ℕ
  | [] => 0
  | h::l => max (h.val+1) (stop l)

theorem stop_le (l : List (Fin n)) : stop l ≤ n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons h l ih => exact max_le h.isLt ih

theorem stop_iff (l : List (Fin n)) (i : Fin n) :
    (∀ k ∈ l,k<i) ↔ stop l ≤ i.val := by
  induction l with
  | nil => simp [stop]
  | cons h l ih => rw [List.forall_mem_cons,ih,stop,max_le_iff]; rfl

def ordinary (r i : ℕ) := if r≤i then 2^i else (0:ℕ)
def dropping (r h i : ℕ) :=
  if i=h then 0 else if r≤i then (if i≤h then 2*2^i else 2^i) else (0:ℕ)

theorem mass {r : ℕ} (e : r ≤ n) :
    (∑ i : Fin n,ordinary r i.val) + 2^r = 2^n := by
  induction n with
  | zero => have : r=0 := by omega
            simp [this]
  | succ n ih =>
    by_cases hr : r ≤ n
    · rw [Fin.sum_univ_castSucc,Fin.val_last,ordinary,if_pos hr,pow_succ]
      simp only [Fin.coe_castSucc]
      specialize ih hr
      omega
    · have er : r=n+1 := by omega
      have z : ∀ i : Fin (n+1),ordinary r i.val=0 :=
        fun i => if_neg (by omega)
      rw [sum_eq_zero (fun i _ => z i),zero_add,er]

theorem drop_mass {r h : ℕ} (e : r ≤ n) (u : h < n) :
    (∑ i : Fin n,dropping r h i.val) + (if r≤h then 2*2^r else 2^r) = 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hr : r ≤ n
    · rw [Fin.sum_univ_castSucc,Fin.val_last,pow_succ]
      simp only [Fin.coe_castSucc]
      by_cases he : h=n
      · subst h
        have q : ∀ i : Fin n,dropping r n i.val = 2*ordinary r i.val := by
          intro i
          simp only [dropping,ordinary,if_neg i.isLt.ne,if_pos i.isLt.le]
          split <;> simp
        simp only [q,←mul_sum,if_pos hr]
        have z : dropping r n n=0 := by simp [dropping]
        rw [z,add_zero,←mul_add,mass hr,mul_comm]
      · have hh : h<n := by omega
        have z : dropping r h n=2^n := by simp [dropping,hh.ne',hr,not_le.mpr hh]
        rw [z]
        specialize ih hr hh
        omega
    · have er : r=n+1 := by omega
      have z : ∀ i : Fin (n+1),dropping r h i.val=0 := by
        intro i
        simp [dropping,show ¬r≤i.val by omega]
      rw [if_neg (by omega)]
      rw [sum_eq_zero (fun i _ => z i),zero_add,er]

theorem all_edges (l : List (Fin n)) :
    (∑ i : Fin n,size (after l (edge i))) + 2^(stop l) = 2^n := by
  have q : ∀ i : Fin n,size (after l (edge i)) = ordinary (stop l) i.val := by
    intro i
    simp only [edge_after,stop_iff,ordinary]
    split
    · exact edge_card _
    · simp [size]
  simp only [q]
  exact mass (stop_le l)

theorem all_projection (l : List (Fin n)) (h : Fin n) :
    (∑ i : Fin n,if i=h then 0 else size (projected h (after l (edge i)))) +
      (if stop l ≤ h.val then 2*2^(stop l) else 2^(stop l)) = 2^n := by
  have q (i : Fin n) : (if i=h then 0 else size (projected h (after l (edge i)))) =
      dropping (stop l) h.val i.val := by
    simp only [projected_mass,stop_iff,dropping,Fin.val_inj,Fin.le_def]
  simp only [q]
  exact drop_mass (stop_le l) h.isLt

#print axioms all_edges
#print axioms all_projection
#print axioms mass
#print axioms drop_mass
end Fold164.Gray
