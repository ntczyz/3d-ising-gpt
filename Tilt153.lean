import Solve153
open Finset Mirror150 Tile148 Return150 PrefixRoot152 Real IsingPair150
open Bridge153 (order)
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace Disjoint153
variable {U : Type*} {b s : ℝ}

def charge (f : U → U → ℝ) : U → List U → ℝ
  | _, [] => 0
  | i, j::l => f i j + charge f j l

def tilt (M : Sq U) (s : ℝ) (f : U → U → ℝ) : Sq U :=
  fun i j => M i j * (1+s*f i j)

theorem tilt_pos (small : |s|≤1/2) (hb : |b|≤1) : 0<1+s*b := by
  have h : |s*b| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg s) hb).trans small
  linarith [abs_le.mp h]

theorem tilt_log (small : |s|≤1/2) (hb : |b|≤1) :
    s*b-2*s^2 ≤ log (1+s*b) := by
  have h := tilt_pos small hb
  have e := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at e
  have lower : 1/2 ≤ 1+s*b := by
    have k : |s*b| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s) hb).trans small
    linarith [abs_le.mp k]
  have b2 : b^2≤1 := by nlinarith [abs_le.mp hb]
  have k : (1+s*b)⁻¹ ≤ 1-s*b+2*s^2 := by
    rw [←one_div,div_le_iff h]
    nlinarith only [mul_le_mul_of_nonneg_left b2 (sq_nonneg s),
      mul_le_mul_of_nonneg_left lower (sq_nonneg s)]
  linarith

theorem tilt_exp (M : Sq U) (f : U → U → ℝ)
    (small : |s|≤1/2) (hf : ∀ i j, |f i j|≤1) (x : U) (p : List U) :
    Words151.productPath (tilt M s f) x p =
      Words151.productPath M x p * exp (charge (fun i j => log (1+s*f i j)) x p) := by
  induction p generalizing x with
  | nil => simp [Words151.productPath,charge]
  | cons y _ ih =>
    rw [Words151.productPath,Words151.productPath,ih,charge,exp_add,exp_log (tilt_pos small (hf x y))]
    unfold tilt
    ring

theorem tilt_lower (f : U → U → ℝ)
    (small : |s|≤1/2) (hf : ∀ i j, |f i j|≤1) (x : U) (p : List U) :
    s*charge f x p - 2*s^2*p.length ≤ charge (fun i j => log (1+s*f i j)) x p := by
  induction p generalizing x with
  | nil => simp [charge]
  | cons y p ih =>
    rw [charge,charge,List.length_cons,Nat.cast_succ]
    linarith [ih y,tilt_log small (hf x y)]

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X : Mat I} {Y : Mat J} {α x : ℝ} {h : Config J → ℝ}

theorem tilt_eigen (ev : Y *ᵥ h = α • h) (f : Config J → Config J → ℝ)
    (zero : ∀ i, ∑ j,Y i j*h j*f i j=0) (s : ℝ) :
    tilt Y s f *ᵥ h = α • h := by
  rw [←ev]
  funext i
  change ∑ j, Y i j * (1+s*f i j) * h j = ∑ j,Y i j*h j
  have e (j) : Y i j * (1+s*f i j) * h j = Y i j*h j+s*(Y i j*h j*f i j) := by ring
  simp only [e,sum_add_distrib,←mul_sum,zero,mul_zero,add_zero]

theorem scalar_upper {M : Mat (I⊕J)} (nn : Positive M) (hp : 0<α) (ph : ∀ i,0<h i)
    (ev : Y *ᵥ h=α • h)
    (tensor : ∀ i j, M i j=X (i ∘ Sum.inl) (j ∘ Sum.inl) * Y (i ∘ Sum.inr) (j ∘ Sum.inr))
    {u : List I} {w : List J} (hu : ∀ i,i∈u) (hw : ∀ j,j∈w)
    {R : ℕ} (hx : Root R u X x) :
    test R (order u w) M (x/α) ≤ 1 := by
  have a := lift_root u R hp ph (start hp ev tensor x) hx
  obtain ⟨zp,v,nv,vp,e⟩ := a
  have np : Positive ((x/α) • M) := fun i j => mul_nonneg zp.le (nn i j)
  have b : Positive (process R ((x/α) • M) (u.map Sum.inl)) := by
    have k (l : List (I⊕J)) {A : Mat (I⊕J)} (z : Positive A) :
        Positive (process R A l) := by
      induction l generalizing A with
      | nil => exact z
      | cons i _ ih => exact ih (positive_cut z (pin i) R)
    exact k _ np
  have k := pass_major R b nv (fun i => (congrFun e i).le) (w.map Sum.inr) plus
  rw [←Restart151.process_append,scalar_read _ _ (u.map Sum.inl ++ w.map Sum.inr) (Bridge153.order_all hu hw) v] at k
  exact le_of_mul_le_mul_right (k.trans_eq (one_mul _).symm) vp

#print axioms tilt_log
#print axioms tilt_lower
#print axioms tilt_eigen
#print axioms scalar_upper
end Disjoint153
