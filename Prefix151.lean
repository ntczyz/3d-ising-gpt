import Restart151
open Finset Mirror150 Tile148 Pauli149 Return150 IsingPair150
open scoped Matrix BigOperators
noncomputable section
namespace Restart151
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q z : ℝ} {E : Finset (I × I)}

def active (u : List I) := passed (fun _ => true) u

theorem pass_append (u w : List I) (s : Config I → Bool) :
    passed s (u++w)=passed (passed s u) w := by
  induction u generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem still_valid (t q z : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (hz : 0<z)
    (E : Finset (I × I)) (u : List I) {R : ℕ} (hr : 0<R) :
    Restricted (process R (z • T t q E) u) (active u) := by
  have d (x y : Config I) : 0 < (z • T t q E) x y :=
    mul_pos hz (entry_pos t q ht lt hq E _ _)
  exact restart ⟨by rw [Matrix.transpose_smul,Mirror150.symmetric],
    fun x y => (d x y).le, by intro _ _ e; contradiction,fun x y _ _ => d x y⟩ hr _

/-- At the final scalar root, *every* partially eliminated matrix has an
    ordinary positive eigenvalue on the surviving states bounded by the same L. -/
theorem prefix_upper (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w)
    (n : ℕ) (root : IsRoot (T t q E) (u++w) (n+2) z) :
    let A := process (n+2) (z • T t q E) u
    let c := q^(D+2)
    ∃ α v, 0<α ∧ (∀ i, 0≤v i) ∧ 0<v plus ∧ A *ᵥ v=α • v ∧
      α ≤ loss c (n+1) ∧
      (∀ i ∈ w, Stable A (changeAt i) c) ∧ process (n+2) A w plus plus=1 := by
  let A := process (n+2) (z • T t q E) u
  let c := q^(D+2)
  have good : Restricted A (active u) :=
    still_valid t q z ht lt hq root.1 E u (Nat.succ_pos _)
  obtain ⟨α,v,ha,nn,vp,e⟩ := supported_pair good (retained u)
  obtain ⟨_,ndw,disj⟩ := List.nodup_append.mp nd
  have st (i : I) (hi : i ∈ w) : Stable A (changeAt i) c := by
    have fresh : i∉u := fun k => List.disjoint_left.mp disj k hi
    exact stable_prefix ((actual _ _ ht lt hq hc E i (hd i)).scale root.1.le) _ _ fresh
  have final : process (n+2) A w plus plus=1 := by
    dsimp only [A]
    rw [←process_append]
    exact root.2
  refine ⟨α,v,ha,nn,vp,e,?_,st,final⟩
  by_contra! hi
  have hl : 1 ≤ loss c (n+1) := (loss_spec _ _).elim le_of_lt (fun a => a.1.le)
  have hbig := lt_of_le_of_lt hl hi
  have len : 1 ≤ (1-Return150.delta c^(n+1))*α := by
    have r := range_delta c
    have pos := sub_pos.mpr (pow_lt_one r.1 r.2 (Nat.succ_ne_zero n))
    have k := mul_le_mul_of_nonneg_left hi.le pos.le
    rw [loss,mul_inv_cancel pos.ne'] at k
    exact k
  have e0 : Minor A (active u) v α := by
    intro i _
    rw [e,Pi.smul_apply,smul_eq_mul]
  have hb := fun i hi => (st i hi).eigen nn ha e
  have g := pass_minor _ hbig.le len w ndw st hb good.support nn e0 plus
  rw [active,←pass_append] at g
  have low := g (retained _)
  dsimp only [A] at low
  rw [←process_append,scalar_read _ _ _ all v,process_append,final,one_mul] at low
  exact (not_lt_of_ge low) (lt_mul_of_one_lt_left vp hbig)

#print axioms still_valid
#print axioms prefix_upper
end Restart151

