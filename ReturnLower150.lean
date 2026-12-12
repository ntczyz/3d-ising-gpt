import Return150
open Finset Mirror150
open scoped Matrix BigOperators
noncomputable section
namespace Return150
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {K : Sq J} {s p : J → Bool} {h : J → ℝ} {δ L : ℝ}

theorem scalar (x y z t a δ : ℝ) (add : x+y=z)
    (hit : (1-δ)*z≤x) (tail : (1-a)*y≤t) (nn : 0≤a) :
    (1-a*δ)*z≤x+t := by
  nlinarith [mul_le_mul_of_nonneg_left hit nn, congrArg (fun w => (1-a)*w) add]

theorem lower_visit (nn : Positive K) (supp : Supported K s)
    (hv : ∀ i, 0 ≤ h i) (big : Minor K s h L) (hl : 1≤L)
    (hit : Hit K p h δ) (d0 : 0≤δ) (d1 : δ≤1)
    (n : ℕ) (i : J) :
    (1-δ^n)*(K *ᵥ h) i ≤ (visit K p n *ᵥ h) i := by
  induction n generalizing i with
  | zero => simp [visit]
  | succ n ih =>
    rw [step_vec,Pi.add_apply,pow_succ]
    refine scalar _ _ _ _ _ _ (congrFun (head K p h) i) (hit i) ?_ (pow_nonneg d0 _)
    have a (j : J) (hj : s j=true) :
        ((1-δ^n) • h) j ≤ (visit K p n *ᵥ h) j := by
      have ge := (le_mul_of_one_le_left (hv j) hl).trans (big j hj)
      exact (mul_le_mul_of_nonneg_left ge (sub_nonneg.mpr
        (pow_le_one _ d0 d1))).trans (ih j)
    have r := subst_le (u:=(1-δ^n) • h) (v:=visit K p n *ᵥ h) (positive_mul nn (positive_gate _)) (right_off supp p) a i
    simpa only [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] using r

theorem lower (nn : Positive K) (supp : Supported K s)
    (hv : ∀ i, 0 ≤ h i) (big : Minor K s h L) (hl : 1≤L)
    (hit : Hit K p h δ) (d0 : 0≤δ) (d1 : δ≤1)
    (n : ℕ) (length : 1 ≤ (1-δ^n)*L) :
    Minor (cut K p (n+1)) (fun i => s i && p i) h L := by
  have tail (i : J) (hi : s i=true) : h i ≤ (visit K p n *ᵥ h) i := by
    calc
      h i ≤ ((1-δ^n)*L)*h i := le_mul_of_one_le_left (hv _) length
      _ = (1-δ^n)*(L*h i) := mul_assoc _ _ _
      _ ≤ (1-δ^n)*(K *ᵥ h) i := mul_le_mul_of_nonneg_left (big i hi)
        (sub_nonneg.mpr (pow_le_one _ d0 d1))
      _ ≤ _ := lower_visit nn supp hv big hl hit d0 d1 n i
  intro i hi
  obtain ⟨hs,hp⟩ := Bool.and_eq_true _ _ |>.mp hi
  rw [apply_cut,if_pos hp,step_vec,Pi.add_apply]
  refine (big i hs).trans ?_
  have a := subst_le (positive_mul nn (positive_gate _)) (right_off supp p) tail i
  exact (congrFun (head K p h) i).symm.le.trans (add_le_add_left a _)

#print axioms scalar
#print axioms lower_visit
#print axioms lower
end Return150
