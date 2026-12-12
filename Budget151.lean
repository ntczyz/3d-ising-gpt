import Words151
import Local151
import ReturnSpectral150

/-! A positive test of the true bridge measure gives a budget on all concatenated
    return words at a scalar root. Multiplicities enter through power_sum. -/
open Finset Mirror150 Return150 Tile148 Pauli149 Words151 Real IsingPair150
open scoped BigOperators Matrix
noncomputable section
namespace Budget151
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {t q α z L : ℝ} {E : Finset (I × I)} {v : Config I → ℝ}
abbrev Track (I : Type*) := List (Config I)

theorem path_nn {A : Sq J} (h : Positive A) (x : J) (w : List J) :
    0 ≤ productPath A x w := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons j l ih => exact mul_nonneg (h x j) (ih j)

theorem diag_le {A : Sq J} (h : Positive A) {g : J → ℝ} (pg : ∀ i, 0<g i)
    (eig : A *ᵥ g=α • g) (m : ℕ) (x : J) : (A^m) x x ≤ α^m := by
  have it : A^m *ᵥ g=α^m • g := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,←Matrix.mulVec_mulVec,eig,Matrix.mulVec_smul,ih,smul_smul,
          pow_succ,mul_comm α]
  apply le_of_mul_le_mul_right _ (pg x)
  have eq : ∑ j, (A^m) x j * g j = α^m * g x := congrFun it x
  exact (single_le_sum (s:=univ) (f:=fun j => (A^m) x j*g j)
    (fun j _ => mul_nonneg (positive_power h m x j) (pg _).le) (mem_univ x)).trans eq.le

def wt (A : Mat I) (z : ℝ) (w : Track I) :=
    z^w.length * productPath A plus w

def BridgeBound (A : Mat I) (Y : Track I → ℝ) :=
    ∀ m, (∑ w ∈ bridges plus m, productPath A plus w * exp (Y w)) ≤
      ∑ w ∈ bridges plus m, productPath A plus w

theorem exact_mass (A : Mat I) (R : ℕ) (l : List I)
    (root : IsRoot A l R z) (k : ℕ) :
    ∑ w ∈ pack plus (words R l) k, wt A z w = 1 := by
  rw [show (∑ w ∈ pack plus (words R l) k, wt A z w)=(test R l A z)^k from
    (power_sum R l A z k).symm,root.2,one_pow]

theorem length_bound {A : Mat I} {Y : Track I → ℝ}
    (pos : Positive A) (pv : ∀ i, 0<v i) (eig : A *ᵥ v=α • v)
    (hz : 0<z) (hl : 0<L) (scale : α*z≤L)
    (tilt : BridgeBound A Y) (m : ℕ) :
    (∑ w ∈ bridges plus m, wt A z w * exp (Y w - w.length*log (2*L))) ≤
      (1/2:ℝ)^(m+1) := by
  have h : 0 < 2*L := by positivity
  have b := tilt m
  rw [bridge_sum] at b
  calc
    _ = (z/(2*L))^(m+1) *
          ∑ w ∈ bridges plus m, productPath A plus w * exp (Y w) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro w hw
      obtain ⟨l,e,rfl⟩ := (bridge_iff plus m w).mp hw
      rw [wt,exp_sub,←Real.log_pow,exp_log (pow_pos h _),List.length_append,e,
          List.length_singleton,div_pow]
      ring
    _ ≤ (z/(2*L))^(m+1) * α^(m+1) :=
        mul_le_mul_of_nonneg_left (b.trans (diag_le pos pv eig _ _)) (by positivity)
    _ ≤ _ := by
      rw [←mul_pow]
      apply pow_le_pow_left _ _ _
      · have p : 0≤α := le_trans (positive_power pos 1 plus plus) (by
          simpa using diag_le pos pv eig 1 plus)
        positivity
      · rw [div_mul_eq_mul_div,div_le_div_iff h (by norm_num)]
        linarith

theorem tilt_sum {A : Mat I} {Y : Track I → ℝ}
    (pos : Positive A) (pv : ∀ i, 0<v i) (eig : A *ᵥ v=α • v)
    (hz : 0<z) (hl : 0<L) (scale : α*z≤L) (tilt : BridgeBound A Y)
    (R : ℕ) (l : List I) (k : ℕ) :
    (∑ w ∈ pack plus (words R l) (k+1), wt A z w * exp (Y w - w.length*log (2*L))) ≤ 1 := by
  refine half_bound R l k _ ?_ (length_bound pos pv eig hz hl scale tilt)
  intro m w _
  exact mul_nonneg (mul_nonneg (pow_nonneg hz.le _) (path_nn pos _ _)) (exp_pos _).le

#print axioms exact_mass
#print axioms length_bound
#print axioms tilt_sum
end Budget151

