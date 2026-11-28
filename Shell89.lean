import Extend88
namespace Shell89
open Harmonic87 Extend88

-- Order twelve of E times the shell, subtracting all fitted mass terms.
-- Entry 'top' is the true Taylor coefficient [t^12]E from the lattice.
def residual (s b top : ℤ) :=
  let e := longer s b
  times e e 10 + s*e.getD 11 0 +
    16*(s*times e e 3+b*e.getD 4 0) +
    320*(s*times e e 1+b*e.getD 2 0) +
    5608*b + 8*b*times e e 2 + 208*b -
    (top+5*e.getD 10 0+16*e.getD 8 0+136*e.getD 6 0+
      1400*e.getD 4 0+17952*e.getD 2 0)

def band12 (s b : ℤ) :=
  88*b*s^4+712*b*s^2+6872*b+s^12+11*s^10-504*s^8+
    2032*s^6+1410*s^4-15551*s^2-133372

theorem mismatch (s b : ℤ) :
    residual s b (band12 s b)=258744-4240*b-80*s^2 := by
  norm_num [residual,band12,longer,band,times,List.range_succ,List.getD]
  ring

-- The displayed transverse momenta all have Z=0 and hence b=0. Even
-- fitting a new constant and both elementary transverse polynomials fails.
theorem no_affine (a c k : ℝ) :
    ¬ (a-2*c+k*0=258424 ∧ a+k*0=258744 ∧ a+2*c+k*0=258424) := by
  rintro ⟨h1,h2,h3⟩
  linarith

-- A symmetric next candidate has 80*t^14*I2^2; its leading transverse
-- coefficient at order twelve is 80*s^2. I3 takes care of the b term.
theorem quadratic_repair (s b : ℤ) :
    residual s b (band12 s b)+4240*b+80*s^2=258744 := by
  rw [mismatch]
  ring

def e (s b : ℤ) := longer s b ++ [band12 s b]

-- F6*E = F7 for all thirteen coefficients at four distinct physical
-- momenta. These input vectors are Fourier sums of Shell89.csv.
theorem four_momenta :
    convolution [1,0,-28,0,292,0,-1540,0,2380,0,-2300,0,-183652] (e 0 0) 13
      =[1,0,-32,0,400,0,-2640,0,7976,0,-9776,0,-185104] ∧
    convolution [1,14,84,242,-60,-4026,-21948,-75046,-177732,-204050,674948,5762210,24799980]
      (e 2 0) 13=[1,16,112,404,316,-5048,-34548,-133044,-343280,-443152,1212712,11446740,51104404] ∧
    convolution [1,-14,84,-242,-60,4026,-21948,75046,-177732,204050,674948,-5762210,24799980]
      (e (-2) 0) 13=[1,-16,112,-404,316,5048,-34548,133044,-343280,443152,1212712,-11446740,51104404] ∧
    convolution [1,0,-28,0,292,0,-1540,0,1740,0,2564,0,-230884] (e 0 (-4)) 13
      =[1,0,-32,0,400,0,-2640,0,7240,0,-1264,0,-259952] := by native_decide

theorem det_coefficient :
    let r := fun s b => residual s b (band12 s b)
    (-4)*((r 2 0-r 0 0)*(-2) - (r (-2) 0-r 0 0)*2) = -5120 := by
  native_decide

end Shell89
