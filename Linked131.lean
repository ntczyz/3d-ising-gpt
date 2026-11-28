import Supports130
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

namespace Linked131
open scoped BigOperators
open PowerSeries
noncomputable section
variable {V : Type} [DecidableEq V]

def zeta {R : Type} [AddCommMonoid R] (f : Finset V → R) (t : Finset V) :=
  ∑ s ∈ t.powerset, f s

theorem restrict_sum {R : Type} [AddCommMonoid R] (f : Finset V → R)
    {t u : Finset V} (h : t⊆u) :
    (∑ s ∈ u.powerset, if s⊆t then f s else 0)=zeta f t := by
  classical
  rw [← Finset.sum_filter]
  have eq : u.powerset.filter (fun s => s⊆t)=t.powerset := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨And.right,fun ht => ⟨ht.trans h, ht⟩⟩
  rw [eq,zeta]

def mix (u : Finset V) (f g : Finset V → ℝ) (s : Finset V) :=
  ∑ x ∈ u.powerset,∑ y ∈ u.powerset,if x∪y=s then f x*g y else 0

theorem eval_mix (u t : Finset V) (ht : t⊆u) (f g : Finset V → ℝ) :
    zeta (mix u f g) t=zeta f t*zeta g t := by
  classical
  unfold zeta mix
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [← show (∑ x∈u.powerset,if x⊆t then f x else 0)=∑ x∈t.powerset,f x
       from restrict_sum f ht,← show (∑ y∈u.powerset,if y⊆t then g y else 0)=∑ y∈t.powerset,g y
       from restrict_sum g ht,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Finset.sum_ite_eq,Finset.mem_powerset,Finset.union_subset_iff]
  by_cases hx : x⊆t <;> by_cases hy : y⊆t <;> simp [hx,hy]

variable (cost : Finset V → Nat)
def atom (k : Nat) (s : Finset V) : ℝ := if k=cost s then 1 else 0
def phi (u : Finset V) (k : Nat) (s : Finset V) : ℝ :=
  2*(k:ℝ)*atom cost k s -
    ∑ j : Fin k,mix u (atom cost (k-j.val)) (fun t => phi u j.val t) s
termination_by k

theorem support_order (u : Finset V) (subadd : ∀ a b,cost (a∪b)≤cost a+cost b)
    (k : Nat) (s : Finset V) (h : k<cost s) : phi cost u k s=0 := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rw [phi,atom,if_neg (Nat.ne_of_lt h),mul_zero,Finset.sum_eq_zero]
    · simp
    · intro j _
      unfold mix
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro y _
      by_cases e : x∪y=s
      · subst s
        rw [if_pos rfl]
        by_cases ha : k-j.val=cost x
        · have hh := subadd x y
          have hj := j.isLt
          exact mul_eq_zero_of_right _ (ih j.val hj y (by omega))
        · simp [atom,ha]
      · simp [e]

def Q (t : Finset V) : PowerSeries ℝ := ∑ s∈t.powerset, X^(cost s)
def energyNum (t : Finset V) : PowerSeries ℝ :=
  ∑ s∈t.powerset,C ℝ (2*(cost s:ℝ))*X^(cost s)
def F (t : Finset V) : PowerSeries ℝ := energyNum cost t*(Q cost t)⁻¹

theorem coeff_Q (t : Finset V) (k : Nat) : coeff ℝ k (Q cost t)=zeta (atom cost k) t := by
  simp [Q,zeta,atom,coeff_X_pow]
theorem coeff_energy (t : Finset V) (k : Nat) :
    coeff ℝ k (energyNum cost t)=2*(k:ℝ)*zeta (atom cost k) t := by
  unfold energyNum zeta
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm (C ℝ _),coeff_mul_C,coeff_X_pow]
  by_cases h : k=cost s <;> simp [atom,h]

theorem Qunit (t : Finset V) (ground : ∀ s⊆t,cost s=0 ↔ s=∅) :
    constantCoeff ℝ (Q cost t)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_Q,zeta,Finset.sum_eq_single ∅]
  · rw [atom,if_pos ((ground ∅ (Finset.empty_subset _)).2 rfl).symm]
  · intro b hb ne
    exact if_neg (fun e => ne ((ground b (Finset.mem_powerset.mp hb)).1 e.symm))
  · simp

theorem eval_phi (u t : Finset V) (ht : t⊆u) (k : Nat) :
    zeta (phi cost u k) t = 2*(k:ℝ)*zeta (atom cost k) t -
       ∑ j : Fin k, zeta (atom cost (k-j.val)) t * zeta (phi cost u j.val) t := by
  unfold zeta
  conv_lhs => arg 2; ext s; rw [phi]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => eval_mix u t ht _ _)

theorem normalized (t : Finset V) (ground : ∀ s⊆t,cost s=0 ↔ s=∅) :
    F cost t * Q cost t=energyNum cost t := by
  rw [F,mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [Qunit cost t ground]; norm_num),mul_one]

theorem extraction (u t : Finset V) (ht : t⊆u) (ground : ∀ s⊆t,cost s=0 ↔ s=∅) (k : Nat) :
    coeff ℝ k (F cost t)=zeta (phi cost u k) t := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have eq := congrArg (coeff ℝ k) (normalized cost t ground)
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ k,
      Finset.sum_range_succ,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,Qunit cost t ground,
      mul_one,coeff_energy] at eq
    rw [eval_phi cost u t ht,eq_sub_iff_add_eq,add_comm]
    convert eq using 2
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih i i.isLt,coeff_Q,mul_comm]

end
end Linked131
