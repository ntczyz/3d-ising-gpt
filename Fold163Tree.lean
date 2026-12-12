import Fold163Edges
open Finset Tile148 Classical Fold160 Fold161 Fold162
open scoped BigOperators
noncomputable section
namespace Fold163
variable {n : ℕ}

def child (p : ArrayC (n+1)) (S : Finset (Key n)) := adjust (merge p) (complete S)

def uniform : (m : ℕ) → ArrayC m → ArrayC m → Prop
  | 0, p,q => both p=both q
  | m+1,p,q => both p=both q ∧ (survivors p).card=(survivors q).card ∧
    ∀ S ∈ survivors p, ∀ T ∈ survivors q,uniform m (child p S) (child q T)

theorem same_tree {n : ℕ} {p q : ArrayC n} (h : positive p) (k : positive q)
    (a : passes p) (b : passes q) (g : both p=both q) : uniform n p q := by
  induction n with
  | zero => exact g
  | succ m ih =>
    rw [uniform]
    refine ⟨g,same_branching h k a b g,?_⟩
    intro S i T j
    have c := (mem_filter.mp (lift i)).2
    have d := (mem_filter.mp (lift j)).2
    apply ih (nn_adjust (nn_merge h) _) (nn_adjust (nn_merge k) _) c d
    rw [next_eq (nn_merge h) c.1,next_eq (nn_merge k) d.1]
    exact same_next (nn_merge h) (nn_merge k) (merged_pass h a) (merged_pass k b)
      (merged_shape h k a b g)

variable {A B D p q r : ℕ}
theorem box_positive (A B D : ℕ) (K : ℝ) : 0<boxZ A B D K := by
  apply sum_pos
  · exact fun _ _ => prod_pos (fun _ _ => Real.exp_pos _)
  · exact ⟨fun _ => false,mem_univ _⟩

theorem initial_pass (ha : A≤2^p) (hb : B≤2^q) (hc : D≤2^r) {K : ℝ} (k : 0≤K) :
    passes (Fold160.init ha hb hc K) := by
  rw [precisely (physical_nn ha hb hc k),←exact_all,all_boxes]
  exact mul_pos (by positivity) (box_positive _ _ _ K)

theorem initial_shape (ha : A≤2^p) (hb : B≤2^q) (hc : D≤2^r)
    {K : ℝ} (k : 0<K) :
    both (Fold160.init ha hb hc K) = univ.image (slot ha hb hc) := by
  have s : 0<Real.sinh K := by
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
  ext e
  by_cases z : e ∈ univ.image (slot ha hb hc) <;>
    simp only [both,mem_filter,mem_univ,true_and,Fold160.init,if_pos,if_neg,z] <;>
      simp [(Real.cosh_pos K).ne',s.ne']

theorem temperature_tree (ha : A≤2^p) (hb : B≤2^q) (hc : D≤2^r)
    {K L : ℝ} (k : K≠0) (l : L≠0) :
    uniform (p+(q+r)) (Fold160.init ha hb hc |K|) (Fold160.init ha hb hc |L|) := by
  apply same_tree (physical_nn ha hb hc (abs_nonneg K)) (physical_nn ha hb hc (abs_nonneg L))
    (initial_pass ha hb hc (abs_nonneg K)) (initial_pass ha hb hc (abs_nonneg L))
  rw [initial_shape ha hb hc (abs_pos.mpr k),initial_shape ha hb hc (abs_pos.mpr l)]

#print axioms same_tree
#print axioms initial_pass
#print axioms temperature_tree
end Fold163
