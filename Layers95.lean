import Quartet95

namespace Layers95
open BigOperators

-- Independent adjacent planes: the same marked pair is inserted in each.
theorem double_layer {S : Type*} [Fintype S] (w f : S → ℝ) :
    (∑ a, ∑ b, (w a*f a)*(w b*f b))=(∑ a, w a*f a)^2 := by
  simp only [← Finset.mul_sum,← Finset.sum_mul,pow_two]

theorem pair_feedback (c g : ℝ) : (2*c*g/4)^2=c^2*g^2/4 := by ring

theorem newton2 {R : Type*} [CommRing R] (ts : List R) :
    (ts.map (·^2)).sum=(Fisher94.coeffs ts 1)^2-2*Fisher94.coeffs ts 2 := by
  induction ts with
  | nil => norm_num [Fisher94.coeffs]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    change _=(Fisher94.coeffs ts 1-t*Fisher94.coeffs ts 0)^2
      -2*(Fisher94.coeffs ts 2-t*Fisher94.coeffs ts 1)
    rw [Fisher94.zero_coeff]
    ring

theorem moment_bound {I : Type*} [Fintype I] (u : I → ℂ) (s B : ℝ)
    (p : ∑ i, (u i)^2=((-s:ℝ):ℂ)) (spos : 0≤s) (bound : ∀ i, ‖u i‖^2≤B) :
    s ≤ Fintype.card I*B := by
  calc
    s = ‖∑ i, (u i)^2‖ := by rw [p,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg spos]
    _ ≤ ∑ i, ‖(u i)^2‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ => by simpa using bound i
    _ = Fintype.card I*B := by simp

-- The nonnegative defect N*r-Re log M has mass N*r. Multiplication by
-- the second angular Fourier phase does not increase its integral norm.
theorem fourier_sum_bound {T : Type*} [Fintype T]
    (h : T → ℝ) (v : T → ℂ) (nonneg : ∀ t, 0≤h t)
    (unit : ∀ t, ‖v t‖=1) :
    ‖∑ t, (h t : ℂ)*v t‖ ≤ ∑ t, h t := by
  calc
    _ ≤ ∑ t, ‖(h t : ℂ)*v t‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun t _ => by
      rw [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg t)]

theorem variance_radius (r variance N : ℝ) (hr : 0<r) (hv : 0<variance)
    (coeff : r^2*variance/4≤N*r) : r≤4*N/variance := by
  apply (le_div_iff hv).2
  apply (mul_le_mul_left hr).mp
  nlinarith

end Layers95
