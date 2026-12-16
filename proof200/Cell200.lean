import Rails200

namespace Cell200
open Series199 Rails200 PowerSeries
noncomputable section
section AtOneOldPair
variable {R : Type*} [CommRing R] (w t u v : R)

def weight (x y r s : R) :=
  (1+w*r)*(1+w*s)*(1+t*x*r)*(1+u*y*s)*(1+v*r*s)

def avg4 (f : R → R → R) := f 1 1+f 1 (-1)+f (-1) 1+f (-1) (-1)
def z (a b g : R) := 1+t*w*a+u*w*b+t*u*w^2*g
def l (a b g : R) := w+t*a+u*w^2*b+t*u*w*g
def r (a b g : R) := w+u*b+t*w^2*a+t*u*w*g
def k (a b g : R) := w^2+w*t*a+w*u*b+t*u*g

/-- For a fixed old pair x,y sum over both new spins. All four right
sides are affine in x,y,x*y, so the same update applies after averaging. -/
theorem configurations (x y : R) :
    avg4 (weight w t u v x y) = 4*(z w t u x y (x*y)+v*k w t u x y (x*y)) ∧
    avg4 (fun i j => i*weight w t u v x y i j) = 4*(l w t u x y (x*y)+v*r w t u x y (x*y)) ∧
    avg4 (fun i j => j*weight w t u v x y i j) = 4*(r w t u x y (x*y)+v*l w t u x y (x*y)) ∧
    avg4 (fun i j => i*j*weight w t u v x y i j) = 4*(k w t u x y (x*y)+v*z w t u x y (x*y)) := by
  simp only [avg4,weight,z,l,r,k]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem difference (a b g : R) :
    (z w t u a b g+v*k w t u a b g)-(k w t u a b g+v*z w t u a b g) =
    (1-v)*(1-w^2)*(1-t*u*g) := by
  simp only [z,k]
  ring
end AtOneOldPair

/-- The limiting coefficient at each degree need only agree with one finite
sample at that degree. No uniform choice of the truncation length is used. -/
theorem stable_order {D w : S} (hw : w^2=1-X) (L : ℕ → S)
    (hp : ∀ n, Rail w (L n)) (hs : ∀ j,∃ n, coeff ℝ j D=coeff ℝ j (L n)) : Good D := by
  constructor
  · intro k
    obtain ⟨n,hn⟩ := hs k
    rw [hn]
    exact (Rails200.all hw (hp n)).1 k
  · obtain ⟨n,hn⟩ := hs 0
    rw [coeff_zero_eq_constantCoeff] at hn
    exact hn.trans (Rails200.all hw (hp n)).2

#print axioms configurations
#print axioms difference
#print axioms stable_order
end
end Cell200
