import PrefixLength152
open Finset Mirror150 Tile148 Return150 Restart151
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace PrefixRoot152
variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {A : Sq J} {v : J → ℝ} {p : J → Bool} {s : ℝ}

theorem missed (nn : Positive A) (ev : A *ᵥ v=v)
    (hs : 0≤s) (fail : ∀ i, s * v i ≤ ((A * gate (off p)) *ᵥ v) i)
    (R : ℕ) (i : J) : (visit A p R *ᵥ v) i ≤ (1-s^R)*v i := by
  induction R generalizing i with
  | zero => simp [visit]
  | succ r ih =>
    have b := subst_le (positive_mul nn (positive_gate (off p)))
      (s:=fun _ => true) (by intro _ _ e; contradiction)
      (u:=visit A p r *ᵥ v) (v:=(1-s^r) • v) (fun j _ => ih j) i
    rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] at b
    have eq := congrFun (head A p v) i
    rw [Pi.add_apply,ev] at eq
    rw [step_vec,Pi.add_apply,pow_succ]
    linarith [mul_le_mul_of_nonneg_left (fail i) (pow_nonneg hs r)]

theorem loss_one {c : ℝ} {f : J → J} (st : Stable A f c)
    (hf : Function.Involutive f) (hp : ∀ x, p (f x)= !(p x))
    (nv : ∀ i, 0≤v i) (ev : A *ᵥ v=v) (R : ℕ) (i : J) :
    (cut A p R *ᵥ v) i ≤ (1-(Stable.chance c)^R)*v i := by
  have e : ∀ i, v i ≤ c * v (f i) := by
    intro j
    simpa only [ev] using st.vec nv j
  have fail (j : J) : Stable.chance c * v j ≤ ((A * gate (off p)) *ᵥ v) j := by
    have k := st.hit hf (p:=off p) (fun x => by simp [off,hp]) nv e j
    rwa [ev] at k
  have span : 0 ≤ Stable.chance c := by unfold Stable.chance; positivity
  rw [apply_cut]
  split
  · exact missed st.pos ev span fail _ _
  · have m : Stable.chance c ≤ 1 := sub_nonneg.mp (range_delta c).1
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one R span m)) (nv _)

variable {t q x : ℝ} {E : Finset (I × I)} {r : ℕ}
theorem local_loss (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (l : List I) (i : I) (fresh : i∉l) (hx : 0<x)
    (v : Config I → ℝ) (nv : ∀ j, 0≤v j)
    (ev : process r (x • T t q E) l *ᵥ v=v) (j : Config I) :
    (process r (x • T t q E) (l++[i]) *ᵥ v) j ≤
      (1-(Stable.chance (q^(D+2)))^r)*v j := by
  rw [process_append,process,process]
  have a := stable_prefix ((actual t q ht lt hq hc E i (hd i)).scale hx.le) r l fresh
  exact loss_one a (change_twice i) (pin_self i) nv ev r j

#print axioms missed
#print axioms loss_one
#print axioms local_loss
end PrefixRoot152
