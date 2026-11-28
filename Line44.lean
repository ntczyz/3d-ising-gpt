import Kink44
namespace Line44
-- n-site one-flip state joins any proper subset already flipped.
theorem leading_update (d sub amp : ℝ) (h : d≠1) :
    amp=d*(amp+sub) ↔ amp=d*sub/(1-d) := by
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm h))]
  constructor <;> intro hh <;> linarith [show d*(amp+sub)=d*amp+d*sub by ring,show amp*(1-d)=amp-d*amp by ring]
-- For independent sets of columns the sum over all previous subsets factors.
theorem apart (ds dt fs ft us ut : ℝ) (hs : fs=ds*us) (ht : ft=dt*ut) :
    fs*ft=(ds*dt)*(us*ut) := by rw [hs,ht];ring

-- The run decomposition U=F+zFU and F=1-h+h U(hz) gives the Riccati relation.
theorem run_eliminate (z h Fnext Unext F : ℝ)
    (split : Unext=Fnext+h*z*Fnext*Unext) (resize : F=1-h+h*Unext) :
    F*(1-h*z*Fnext)=(1-h)*(1-h*z*Fnext)+h*Fnext := by
  have hmul : Unext*(1-h*z*Fnext)=Fnext := by
    calc _ = Unext - h*z*Fnext*Unext := by ring
         _ = Fnext := by linarith
  rw [resize,add_mul, mul_assoc h Unext, hmul]

-- B(z/h)+B(hz)=[2-(1-h)z]B(z); the shifted numerator gives the two transfers.
theorem linearize (z h bminus b bplus a aplus : ℝ)
    (ha : z*a=b-bminus) (hap : h*z*aplus=bplus-b)
    (lin : bminus+bplus=(2-(1-h)*z)*b) (hz : z≠0) :
    b=bplus-h*z*aplus ∧ a=(1-h)*b+h*aplus := by
  constructor
  · linarith
  · apply mul_left_cancel₀ hz
    calc z*a = b-bminus := ha
         _ = z*((1-h)*b+h*aplus) := by nlinarith [hap,lin]
theorem series_step (g h bn prev : ℝ) (hg : 0<g) (hg1 : g<1) :
    (1/g+g-2)*bn= -(1-h)*prev ↔ bn= -(1-h)*g*prev/(1-g)^2 := by
  have hn : (1-g)^2≠0 := pow_ne_zero _ (by linarith)
  rw [eq_div_iff hn]
  have e : g*(1/g+g-2)=(1-g)^2 := by field_simp;ring
  constructor
  · intro s
    calc bn*(1-g)^2 = g*((1/g+g-2)*bn) := by rw [←e];ring
         _ = _ := by rw [s];ring
  · intro s
    apply mul_left_cancel₀ hg.ne'
    calc g*((1/g+g-2)*bn) = bn*(1-g)^2 := by rw [←e];ring
         _ = g*(-(1-h)*prev) := by rw [s];ring

theorem first_coeff (h : ℝ) (h0 : h≠0) (h1 : h≠1) :
    (-(1-h)*h/(1-h)^2)*(1-1/h)=1 := by
  have hh : 1-h≠0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp [h0,hh];ring
end Line44

