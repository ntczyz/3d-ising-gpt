import Corner158Perron
import Flip158
open Finset Tile148 Mirror150 Bridge155 Corner156 Flip158
open scoped Matrix BigOperators
noncomputable section
namespace Corner158

def fixed (c : U) (n : ℕ) : L n := fun _ => c

theorem fixed_row (c : U) (n : ℕ) (x : L n) :
    Q (A c) n (fixed c n) x = if fixed c n=x then A c else 0 := by
  induction n with
  | zero =>
    rw [Q_zero,if_pos (Subsingleton.elim _ _)]
  | succ n ih =>
    have h : fixed c (n+1)=Fin.cons c (fixed c n) := by
      rw [←Fin.cons_self_tail (fixed c (n+1))]
      rfl
    rw [h,←Fin.cons_self_tail x,Q_cons,sub_self,zero_mul,zero_add,ih]
    by_cases e : c=x 0
    · by_cases f : fixed c n=Fin.tail x
      · rw [if_pos e,if_pos f,←e,←f,if_pos rfl]
      · have ne : (Fin.cons c (fixed c n) : L (n+1))≠Fin.cons (x 0) (Fin.tail x) := by
          intro k
          apply f
          simpa only [Fin.tail_cons] using congrArg (fun z : L (n+1) => Fin.tail z) k
        rw [if_pos e,if_neg f,if_neg ne]
    · have ne : (Fin.cons c (fixed c n) : L (n+1))≠Fin.cons (x 0) (Fin.tail x) := by
        intro k
        apply e
        simpa only [Fin.cons_zero] using congrFun k 0
      rw [if_neg e,if_neg ne]

theorem fixed_action (c : U) (n : ℕ) (h : L n → ℝ) :
    (Q (A c) n *ᵥ h) (fixed c n)=A c*h (fixed c n) := by
  simp only [Matrix.mulVec,Matrix.dotProduct,fixed_row,ite_mul,zero_mul,sum_ite_eq,
    mem_univ,ite_true]

theorem charge_of_comm {t α : ℝ} (ht : 0<t) (lt : t<1) (c : U) (n : ℕ)
    {h : L n → ℝ} (p : Words155.Pair (dressed t F c n) h α)
    (e : Q (A c) n * dressed t F c n=dressed t F c n * Q (A c) n) :
    Q (A c) n *ᵥ h=A c • h :=
  anchored p (Words156.dressed_pos ht lt _ _ _) e (fixed c n) _ (fixed_action c n h)

#print axioms fixed_row
#print axioms fixed_action
#print axioms charge_of_comm
end Corner158
