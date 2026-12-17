import Bond215
namespace Colors215
open Finset
noncomputable section

theorem path_all (d : ℕ) (c : Fin (d+1)→Bool)
    (h : good Fin.castSucc Fin.succ {Fin.last d} univ c) : c = fun _ => true := by
  have a (i : Fin (d+1)) : c i=c 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact (h.2 j (mem_univ j)).symm.trans ih
  funext i
  exact (a i).trans ((a (Fin.last d)).symm.trans (h.1 _ (mem_singleton_self _)))

theorem cut_if_missing (d : ℕ) (F : Finset (Fin d)) (j : Fin d) (m : j∉F) :
    ∃ c, good Fin.castSucc Fin.succ {Fin.last d} F c ∧ c 0 = false := by
  let c (i : Fin (d+1)) := decide (j.val < i.val)
  refine ⟨c,⟨?_,?_⟩,by simp [c]⟩
  · intro i hi
    rw [mem_singleton.mp hi]
    simp [c,j.isLt]
  · intro i hi
    have a : i.val ≠ j.val := fun t => m ((Fin.ext t : i=j) ▸ hi)
    dsimp [c]
    have q : (j.val < i.val) ↔ (j.val < i.val+1) := by omega
    simp [q]

theorem path_bias (d : ℕ) (F : Finset (Fin d)) :
    bias Fin.castSucc Fin.succ {Fin.last d} F 0 = if F=univ then 1 else 0 := by
  by_cases a : F=univ
  · subst F
    rw [if_pos rfl,bias,sum_eq_single (fun _ => true)]
    · have h : good Fin.castSucc Fin.succ {Fin.last d} univ (fun _ => true) :=
        ⟨fun _ _ => rfl,fun _ _ => rfl⟩
      simp [h,sgn]
    · intro c _ h
      exact if_neg (fun e => h (path_all d c e))
    · simp
  · rw [if_neg a]
    have gap : ∃ j, j∉F := by
      by_contra! e
      exact a (eq_univ_of_forall e)
    obtain ⟨j,hj⟩ := gap
    obtain ⟨s,k,h⟩ := cut_if_missing _ _ j hj
    exact free_cancel _ _ _ _ _ s k h

theorem pathSum (d : ℕ) (x : ℝ) :
    cluster Fin.castSucc Fin.succ {Fin.last d} univ 0 x = (1-x)^d := by
  rw [cluster_sum,sum_eq_single univ]
  · simp [path_bias,cost]
  · intro F _ h
    rw [path_bias,if_neg h,mul_zero]
  · simp

#print axioms path_all
#print axioms cut_if_missing
#print axioms path_bias
#print axioms pathSum
end
end Colors215
