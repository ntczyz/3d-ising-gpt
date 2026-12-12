import Words159Bound
open Finset
open scoped BigOperators
noncomputable section
namespace Words159
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {l : List ℝ} {r x y : ℝ} {v w : X → ℝ} {o : X}

theorem big_gap (rp : 0<r) (ok : Legal l) (h : 1≤x) :
    x-1≤(1+r)*(val (r::l) x-val l x) := by
  have xp := zero_lt_one.trans_le h
  rw [gap xp rp,←mul_div_assoc,le_div_iff (by positivity)]
  have k : 1+r*x ≤ (1+r)*val l x :=
    (show 1+r*x≤(1+r)*x by linarith).trans
      (mul_le_mul_of_nonneg_left (high ok h) (by positivity))
  convert mul_le_mul_of_nonneg_left k (sub_nonneg.mpr h) using 1
  ring

theorem small_gap (rp : 0<r) (ok : Legal l) (xp : 0<x)
    (b : min x 1 ≤ y) :
    val l x-val (r::l) x ≤ cost l*y^(l.length+1) := by
  by_cases h : x≤1
  · rw [min_eq_left h] at b
    exact (sub_le_self _ (positive (prepend rp ok) xp).le).trans
      ((power_bound ok xp.le).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left xp.le b _) (cost_pos ok).le))
  have h1 := le_of_not_ge h
  rw [min_eq_right h1] at b
  have pp := mul_pos (cost_pos ok) (pow_pos (zero_lt_one.trans_le b) (l.length+1))
  have k := (sub_nonneg.mpr h1).trans (big_gap rp ok h1)
  have s := nonneg_of_mul_nonneg_right k (by positivity : 0<1+r)
  exact (sub_nonpos.mpr (sub_nonneg.mp s)).trans pp.le

theorem lower_error (ok : Legal l) (vp : ∀ i,0<v i)
    (top : ∀ i,v i≤v o) (b : ∀ i,min (v i) 1≤w i)
    (cross : v o≤y ∧ y≤1 ∨ 1≤y ∧ y≤v o)
    (root : stat l v=1) :
    y≤1 ∧ 1-y≤cost l*∑ i∈univ.erase o,w i^(l.length+1) := by
  have k : v o≤1 := by
    by_contra! h
    exact h.not_le ((witness ok vp h.le).trans root.le)
  have e : v o≤y ∧ y≤1 := by
    rcases cross with a|⟨p,q⟩
    · exact a
    · exact ⟨k.trans p,q.trans k⟩
  refine ⟨e.2,?_⟩
  have a := (low ok (vp o).le k).trans e.1
  rw [stat,←add_sum_erase _ _ (mem_univ o)] at root
  refine le_trans (show 1-y≤∑ i∈univ.erase o,val l (v i) by linarith only [root,a]) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have z := b i
  rw [min_eq_left ((top i).trans k)] at z
  exact (power_bound ok (vp i).le).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left (vp i).le z _) (cost_pos ok).le)

theorem upper_error (rp : 0<r) (ok : Legal l) (vp : ∀ i,0<v i)
    (top : ∀ i,v i≤v o) (b : ∀ i,min (v i) 1≤w i)
    (cross : v o≤y ∧ y≤1 ∨ 1≤y ∧ y≤v o)
    (root : stat (r::l) v=stat l v) :
    1≤y ∧ y-1≤cost (r::l)*∑ i∈univ.erase o,w i^(l.length+1) := by
  have k : 1≤v o := by
    by_contra! h
    exact (below rp ok vp top h).ne root
  have e : 1≤y ∧ y≤v o := by
    rcases cross with ⟨p,q⟩|a
    · exact ⟨k.trans p,q.trans k⟩
    · exact a
  refine ⟨e.1,((sub_le_sub_right e.2 1).trans (big_gap rp ok k)).trans ?_⟩
  rw [cost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [stat,stat,←add_sum_erase _ _ (mem_univ o),←add_sum_erase _ (fun i => val l (v i))
    (mem_univ o)] at root
  have eq : val (r::l) (v o)-val l (v o) =
      ∑ i∈univ.erase o,(val l (v i)-val (r::l) (v i)) := by
    rw [sum_sub_distrib]
    linarith only [root]
  rw [eq,mul_sum]
  exact sum_le_sum (fun i _ => small_gap rp ok (vp i) (b i))

#print axioms lower_error
#print axioms upper_error
end Words159
