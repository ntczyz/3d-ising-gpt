import Kernel202
namespace Pinned215
noncomputable section

theorem interval (p f m s T t Z α : ℝ)
    (e : 0 ≤ p-s ∧ p-s ≤ f-m) (h : 0 ≤ α) (b : α≤1/2)
    (a : (1-α)^2*p≤T ∧ T≤(1+α)^2*p)
    (c : (1-α)^2*f≤t ∧ t≤(1+α)^2*f) (z : Z≤m) :
    T/(1+α)^2-t/(1-α)^2+Z ≤ s ∧ s≤T/(1-α)^2 := by
  have l : 0<1-α := by linarith
  have x : T/(1+α)^2 ≤ p := (div_le_iff (by positivity)).mpr (by linarith)
  have y : f ≤ t/(1-α)^2 := (le_div_iff (by positivity)).mpr (by linarith)
  have w : p ≤ T/(1-α)^2 := (le_div_iff (by positivity)).mpr (by linarith)
  constructor <;> linarith

theorem width (J R y a b m : ℝ) (w : 0≤a) (v : a≤1/2)
    (j : (1-a)^2*y≤J ∧ J≤(1+a)^2*y) (u : y≤1)
    (h : (1-a)^2*b≤R ∧ R≤(1+a)^2*b) (l : b≤1) :
    J/(1-a)^2-(J/(1+a)^2-R/(1-a)^2+m) ≤ 32*a+b-m := by
  have p : 0<1-a := by linarith
  have x (Y T : ℝ) (t : Y≤1) (i : T≤(1+a)^2*Y) : T/(1-a)^2 ≤ Y + 16*a := by
    rw [div_le_iff (by positivity)]
    have g : 1/4 ≤ (1-a)^2 := by nlinarith
    linarith only [i,mul_le_mul_of_nonneg_left g w,mul_le_mul_of_nonneg_left t w]
  have better : J/(1-a)^2-J/(1+a)^2 ≤ 16*a := by
    have o : J/(1+a)^2 ≤ 1 := by
      rw [div_le_iff (by positivity)]
      linarith only [j.2,mul_le_mul_of_nonneg_left u (sq_nonneg (1+a))]
    have g : J ≤ (1+a)^2*(J/(1+a)^2) := (mul_div_cancel₀ _ (by positivity)).symm.le
    exact sub_le_iff_le_add.mpr (by linarith only [x _ _ o g])
  linarith only [better,x _ _ l h.2]

#print axioms interval
#print axioms width
end
end Pinned215
