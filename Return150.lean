import Mirror150Renew

/-! A uniform spectral bracket for arbitrarily many nested first-return
    reductions. All levels use restrictions of the original test vector. -/
open Finset Mirror150
open scoped Matrix BigOperators
noncomputable section
namespace Return150
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {K : Sq J} {s p : J → Bool} {h : J → ℝ} {δ L : ℝ}

def visit (K : Sq J) (p : J → Bool) (n : ℕ) : Sq J :=
  ∑ j ∈ range n, (K * gate (off p))^j * K * gate p

def cut (K : Sq J) (p : J → Bool) (n : ℕ) : Sq J := gate p * visit K p n

def Supported (K : Sq J) (s : J → Bool) := ∀ i j, s j=false → K i j=0
def Major (K : Sq J) (h : J → ℝ) := ∀ i, (K *ᵥ h) i ≤ h i
def Minor (K : Sq J) (s : J → Bool) (h : J → ℝ) (L : ℝ) :=
  ∀ i, s i=true → L*h i ≤ (K *ᵥ h) i
def Hit (K : Sq J) (p : J → Bool) (h : J → ℝ) (δ : ℝ) :=
  ∀ i, (1-δ)*(K *ᵥ h) i ≤ ((K * gate p) *ᵥ h) i

theorem cut_sum (K : Sq J) (p : J → Bool) (n : ℕ) :
    cut K p n = ∑ j ∈ range n, first K p j := by
  simp only [cut,visit,Matrix.mul_sum,first,mul_assoc]

theorem step (K : Sq J) (p : J → Bool) (n : ℕ) :
    visit K p (n+1) = K * gate p + (K * gate (off p)) * visit K p n := by
  rw [visit,visit,sum_range_succ',Matrix.mul_sum,add_comm]
  simp only [pow_zero,one_mul,pow_succ',mul_assoc]

theorem step_vec (K : Sq J) (p : J → Bool) (h : J → ℝ) (n : ℕ) :
    visit K p (n+1) *ᵥ h =
      (K * gate p) *ᵥ h + (K * gate (off p)) *ᵥ (visit K p n *ᵥ h) := by
  rw [step,Matrix.add_mulVec,Matrix.mulVec_mulVec]

theorem head (K : Sq J) (p : J → Bool) (h : J → ℝ) :
    (K * gate p) *ᵥ h + (K * gate (off p)) *ᵥ h = K *ᵥ h := by
  rw [←Matrix.add_mulVec,←mul_add,partition,mul_one]

theorem apply_cut (K : Sq J) (p : J → Bool) (n : ℕ) (h : J → ℝ) (i : J) :
    (cut K p n *ᵥ h) i = if p i then (visit K p n *ᵥ h) i else 0 := by
  simp only [cut,gate,Matrix.mulVec,Matrix.dotProduct,Matrix.diagonal_mul]
  cases e : p i <;> simp [e]

theorem subst_le {u v : J → ℝ} (nn : Positive K) (support : Supported K s)
    (e : ∀ i, s i=true → u i≤v i) (i : J) : (K *ᵥ u) i ≤ (K *ᵥ v) i := by
  apply sum_le_sum
  intro j _
  cases a : s j with
  | false => simp [support i j a]
  | true => exact mul_le_mul_of_nonneg_left (e j a) (nn i j)

theorem right_off (supp : Supported K s) (p : J → Bool) :
    Supported (K * gate (off p)) s := by
  intro i j e
  rw [gate,Matrix.mul_diagonal,supp _ _ e,zero_mul]

theorem upper (nn : Positive K) (hv : ∀ i, 0 ≤ h i) (u : Major K h)
    (p : J → Bool) (n : ℕ) : Major (cut K p n) h := by
  have r (n : ℕ) : Major (visit K p n) h := by
    induction n with
    | zero =>
      intro i
      simpa [visit] using hv i
    | succ n ih =>
      intro i
      have a := subst_le (positive_mul nn (positive_gate (off p)))
        (s:=fun _ => true) (by intro x y e; contradiction)
        (u:=visit K p n *ᵥ h) (v:=h) (fun j _ => ih j) i
      rw [step_vec,Pi.add_apply]
      refine (add_le_add_left a _).trans ?_
      rw [←Pi.add_apply,head]
      exact u i
  intro i
  rw [apply_cut]
  split
  · exact r n i
  · exact hv i

theorem supported_cut (supp : Supported K s) (p : J → Bool) (n : ℕ) :
    Supported (cut K p n) (fun i => s i && p i) := by
  intro i j e
  rw [cut_sum,Matrix.sum_apply]
  apply sum_eq_zero
  intro k _
  cases a : p j with
  | false => simp [first,gate,Matrix.mul_diagonal,a]
  | true =>
    have b : s j=false := by simpa [a] using e
    rw [first,gate,Matrix.mul_diagonal,Matrix.mul_apply]
    simp [supp _ j b]

theorem positive_cut (nn : Positive K) (p : J → Bool) (n : ℕ) :
    Positive (cut K p n) := by
  intro i j
  rw [cut_sum,Matrix.sum_apply]
  exact sum_nonneg fun k _ => positive_first nn p k _ _

#print axioms upper
#print axioms supported_cut
end Return150
