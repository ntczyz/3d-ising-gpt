import Project86

namespace Harmonic87

-- Exact coefficient of a product of truncated integer series.
def times (a b : List ℤ) (n : ℕ) : ℤ :=
  ((List.range (n+1)).map (fun j => a.getD j 0 * b.getD (n-j) 0)).sum

def convolution (a b : List ℤ) (n : ℕ) : List ℤ :=
  (List.range n).map (times a b)

-- Compare d=4 and d=5 using t² as variable at the two special momenta.
theorem split_check :
    convolution [1,-20,124,-332,-1948] [1,-4,-4,-44,-724] 5
      = [1,-24,200,-792,-960] ∧
    convolution [1,-20,124,-332,-1500] [1,-4,-4,-44,-628] 5
      = [1,-24,200,-792,-416] := by decide

-- Separation of the simple band: the residual in its adjacent-distance
-- quotient can be estimated before dividing by the invertible lower row.
theorem band_test {R : Type*} [CommRing R] (t e w u v : R) (d : ℕ) :
    (w*e^(d+1)+t^(2*(d+1)+2)*v) -
       e*(w*e^d+t^(2*d+2)*u) = t^(2*d+2)*(t^2*v-e*u) := by
  rw [show 2*(d+1)+2=(2*d+2)+2 by omega,pow_add t,pow_succ e]
  ring

-- Affinely changing a symmetric law preserves zero third central moment.
-- In the Ising law for r/t its t^4 coefficient is 48.
theorem skew_check :
    let m1 : List ℤ := [1,4,40]
    let m2 : List ℤ := [1,12,176]
    let m3 : List ℤ := [1,24,504]
    m3.getD 2 0 - 3*times m1 m2 2 +
      2*times (convolution m1 m1 3) m1 2 = 48 := by decide

end Harmonic87

namespace Harmonic87

def band (s b : ℤ) : List ℤ :=
  [1,s,s^2-4,s^3-7*s,s^4-9*s^2-4,s^5-10*s^3-7*s,
   s^6-10*s^4-18*s^2-44,s^7-9*s^5-44*s^3+17*s,
   s^8-7*s^6-90*s^4+178*s^2-628+24*b,
   s^9-4*s^7-159*s^5+482*s^3-655*s+40*b*s]

theorem no_single_energy :
    ¬ ∃ f : ℤ → ℤ, ∀ y z : ℤ,
      (band (y+z) (y*z)).getD 8 0 = f (y+z) := by
  rintro ⟨f,h⟩
  have h1 := h (-2) 2
  have h2 := h 0 0
  norm_num [band,List.getD] at h1 h2
  omega

-- List of exact numerators after moving the proposed cubic surface
-- to one side and multiplying by E, with X=1/(tE)+tE.
-- Expand through degree nine, allowing 320*t^10 in the I2 coefficient.
theorem cubic_surface (s b : ℤ) :
    let e := band s b
    let mass : List ℤ := [1,0,5,0,16,0,136,0,1400]
    ∀ n : Fin 10,
      (if n.val=0 then 1 else 0) +
      (if 2≤n.val then times e e (n.val-2) else 0) +
      (if 1≤n.val then s*e.getD (n.val-1) 0 else 0) +
      (if n.val=7 then 16*s else 0) +
      (if n.val=8 then 24*b else 0) +
      (if n.val=9 then 336*s+16*b*s else 0) = times mass e n.val := by
  intro e mass n
  fin_cases n <;> norm_num [e,mass,times,band,List.range_succ,List.getD] <;> ring

end Harmonic87
