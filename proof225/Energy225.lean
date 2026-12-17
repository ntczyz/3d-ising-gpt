import Kernel202
set_option autoImplicit false
namespace Certificate225
noncomputable section

def lower (a J : ℝ) : ℝ := J/(1+a)^2
def radius (a : ℝ) : ℝ := 2*a/(1+a)
def corrected (a J : ℝ) : ℝ := lower a J + radius a
def width (a : ℝ) : ℝ := 4*a/(1+a)^2
def bond (A B : ℝ) : ℝ := (1+A)*B-A

theorem approx (a M J : ℝ) (h : 0 ≤ a) (u : M ≤ 1)
    (j : (1-a)^2*M≤J ∧ J≤(1+a)^2*M) :
    0≤M-lower a J ∧ M-lower a J≤width a := by
  have pos : 0 < (1+a)^2 := by positivity
  unfold lower width
  constructor
  · exact sub_nonneg.mpr ((div_le_iff pos).mpr (by linarith only [j.2]))
  · rw [sub_le_iff_le_add, ←add_div, le_div_iff pos]
    linarith only [j.1,mul_le_mul_of_nonneg_left u h]

theorem centered (a M J : ℝ) (h : 0 ≤ a) (u : M ≤ 1)
    (j : (1-a)^2*M≤J ∧ J≤(1+a)^2*M) :
    |corrected a J - M| ≤ radius a := by
  obtain ⟨l,v⟩ := approx a M J h u j
  have t : width a≤2*radius a := by
    unfold width radius
    rw [←mul_div_assoc, div_le_div_iff (by positivity) (by positivity)]
    linarith only [mul_nonneg (sq_nonneg a) (show 0≤1+a by linarith)]
  unfold corrected
  rw [abs_le]
  constructor <;> linarith only [l,v,t]

theorem rangeLow (a M J : ℝ) (h : 0 ≤ a) (p : 0 ≤ M) (u : M ≤ 1)
    (j : (1-a)^2*M≤J ∧ J≤(1+a)^2*M) :
    0 ≤ lower a J ∧ lower a J ≤ 1 := by
  constructor
  · exact div_nonneg ((mul_nonneg (sq_nonneg _) p).trans j.1) (sq_nonneg _)
  · exact (sub_nonneg.mp (approx a M J h u j).1).trans u

theorem bond_error (M N A B γ : ℝ) (u : 0≤M-A ∧ M-A≤γ)
    (v : 0≤N-B ∧ N-B≤γ) (x : 0≤A ∧ A≤1) (y : 0≤N ∧ N≤1) :
    -2*γ≤bond A B-bond M N ∧ bond A B-bond M N≤γ := by
  have p := mul_nonneg u.1 (sub_nonneg.mpr y.2)
  have q := mul_nonneg v.1 (show 0≤1+A by linarith only [x.1])
  have l := mul_le_of_le_one_right u.1 (show 1-N≤1 by linarith only [y.1])
  have g := mul_le_mul_of_nonneg_left (show 1+A≤2 by linarith only [x.2]) v.1
  unfold bond
  constructor <;> linarith only [p,q,l,g,u.2,v.2]

theorem fieldRebate (E U V A B c γ : ℝ) (x : V-c≤E) (y : -2*γ≤A-U)
    (z : B-V≤γ) : U-E≤A-B+3*γ+c := by linarith

#print axioms approx
#print axioms centered
#print axioms rangeLow
#print axioms bond_error
#print axioms fieldRebate
end
end Certificate225
