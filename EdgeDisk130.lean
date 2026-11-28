import DiskGas130
import Mathlib.Tactic.FieldSimp

namespace EdgeDisk130
open scoped BigOperators
open WallGas130
noncomputable section
variable {B F : Type} [DecidableEq B]
section Algebra
variable [CommRing F]
variable (G : Grid B) (w : B → F)

def twist (a : B) (x : B) := if x=a then -w x else w x

theorem outside {v : Finset B} {a : B} (ha : a∉v) :
    G.Z (twist w a) v=G.Z w v := by
  unfold Grid.Z
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.prod_congr rfl
  intro x hx
  exact if_neg (fun (e : x=a) => ha (e ▸ d.property.1 hx))

theorem inside {p : Finset B} {a : B} (ha : a∈p) :
    (∏ x ∈ p,twist w a x)= -(∏ x ∈ p,w x) := by
  rw [←Finset.mul_prod_erase p (twist w a) ha,←Finset.mul_prod_erase p w ha]
  have same : (∏ x ∈ p.erase a,twist w a x)=∏ x ∈ p.erase a,w x :=
    Finset.prod_congr rfl (fun _ h => if_neg (Finset.mem_erase.mp h).1)
  rw [same]
  simp [twist]

theorem source (u : Finset B) (a : B) :
    G.Z (twist w a) u = 2*G.Z w (u.erase a) - G.Z w u := by
  classical
  rw [G.recurrence (twist w a) u a, G.recurrence w u a,
      outside G w (Finset.not_mem_erase a u)]
  have term (p : G.Rooted u a) : (∏ x ∈ p.val.val,twist w a x)*
      G.Z (twist w a) (G.far u p.val.val)=
      -((∏ x ∈ p.val.val,w x)*G.Z w (G.far u p.val.val)) := by
    have ha : a∉G.far u p.val.val := fun h =>
      ((G.in_far).1 h).2 a p.property.1 (Or.inl rfl)
    rw [inside w p.property.1,outside G w ha,neg_mul]
  simp_rw [term]
  rw [Finset.sum_neg_distrib]
  ring

end Algebra
variable [NormedField F] (G : Grid B) (w : B → F)

theorem estimate (M : ℝ) (hM : 1≤M) (budget : DiskGas130.Budget G w M)
    (u : Finset B) (a : B) (ha : a∈u) :
    ‖1-G.Z (twist w a) u/G.Z w u‖≤2*(M-1) := by
  have nz := DiskGas130.zero_free G w M hM budget u
  have pair := DiskGas130.one_step G w M hM budget u a ha
    (DiskGas130.nested G w M hM budget (u.erase a))
  have hdiff : ‖G.Z w u-G.Z w (u.erase a)‖≤(M-1)*‖G.Z w u‖ := by
    have h := mul_le_mul_of_nonneg_left pair.1 (sub_nonneg.mpr hM)
    by_contra! bad
    have hc := mul_lt_mul_of_pos_left bad (show 0<M by linarith)
    nlinarith [pair.2]
  have eq : 1-G.Z (twist w a) u/G.Z w u =
      ((G.Z w u-G.Z w (u.erase a))+(G.Z w u-G.Z w (u.erase a)))/G.Z w u := by
    rw [source G w]
    field_simp
    ring
  rw [eq,norm_div,div_le_iff (norm_pos_iff.mpr nz)]
  exact (norm_add_le _ _).trans (by linarith)

end
end EdgeDisk130
