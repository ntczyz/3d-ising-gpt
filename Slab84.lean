import Count59

namespace Slab84

-- Normalized spin sum after pinning the five other same-sublattice
-- neighbors with net spin +1. Their common scalar cancels in contrasts.
noncomputable def star (t u x y z q : ℝ) :=
  ((1+t*x)*(1+t*y)*(1+t*z)*(1+u)*(1+u*q) +
   (1-t*x)*(1-t*y)*(1-t*z)*(1-u)*(1-u*q))/2

theorem spin_sum (t u x y z : ℝ) :
    let d := 1+t^2*(x*y+y*z+z*x)
    let v := t*(x+y+z)+t^3*x*y*z
    star t u x y z 1 = (1+u^2)*d+2*u*v ∧
      star t u x y z (-1) = (1-u^2)*d := by
  dsimp [star]
  constructor <;> ring

-- A triple with one minus sign has odd/even ratio t. All equal gives tanh(3K).
theorem representatives (t : ℝ) :
    t*(1+1-1)+t^3*(1*1*(-1)) = t*(1+t^2*(1-1-1)) ∧
    t*(1+1+1)+t^3*(1*1*1) = 3*t+t^3 := by constructor <;> ring

-- Flipping the fourth spin in any pair Hamiltonian gives an affine
-- function of the other three. Its alternating third difference vanishes.
theorem affine_contrast (h a b c : ℝ) :
    let f := fun (x y z : ℝ) => h+a*x+b*y+c*z
    f 1 1 1 - f (-1) 1 1 - f 1 (-1) 1 - f 1 1 (-1)
      + f 1 (-1) (-1) + f (-1) 1 (-1) + f (-1) (-1) 1
      - f (-1) (-1) (-1) = 0 := by dsimp; ring

-- For the pinned one-spin sum, compare the two products directly.
-- Tanh(3K) has numerator v and denominator d.
theorem contrast_gap (s t : ℝ) :
    let d := 1+3*t^2
    let v := 3*t+t^3
    (d-s*v)*(1+s*t)^3-(d+s*v)*(1-s*t)^3
      = 16*s*t^3*(1-s^2) := by dsimp; ring

theorem pinned_obstruction (t : ℝ) (ht : 0<t) (ht' : t<1) :
    let s := 2*t^2/(1+t^2)
    (1+3*t^2+s*(3*t+t^3))*(1-s*t)^3 <
      (1+3*t^2-s*(3*t+t^3))*(1+s*t)^3 := by
  let s := 2*t^2/(1+t^2)
  have hs : 0<s := by dsimp [s]; positivity
  have h1 : s<1 := by
    dsimp [s]
    apply (div_lt_iff (by positivity)).2
    nlinarith [mul_pos (sub_pos.mpr ht') (show 0<1+t by linarith)]
  have h2 : 0<1-s^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+s by linarith)]
  have hg := contrast_gap s t
  dsimp only at hg
  change (1+3*t^2+s*(3*t+t^3))*(1-s*t)^3 < _
  linarith [show 0<16*s*t^3*(1-s^2) by positivity]

end Slab84

namespace Slab84
open BigOperators

-- Group labels may depend on the geometry. Exact row sums into every
-- class guarantee that its positive eigenvector lifts to every physical row.
theorem lift_positive_mode {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (g : I → C) (T : I → I → ℝ) (Q : C → C → ℝ) (v : C → ℝ) (r : ℝ)
    (rows : ∀ i c, (∑ j, if g j=c then T i j else 0) = Q (g i) c)
    (ev : ∀ a, (∑ c, Q a c * v c) = r*v a) (pos : ∀ c, 0<v c) :
    (∀ i, 0<v (g i)) ∧ (∀ i, (∑ j, T i j*v (g j)) = r*v (g i)) := by
  refine ⟨fun i => pos (g i), ?_⟩
  intro i
  rw [← ev (g i)]
  simp_rw [← rows i, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp
end Slab84

namespace Slab84

abbrev Site := Int × Int × Int

def steps : List Site :=
  [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]

-- Return the height spans of rooted oriented self-avoiding polygons.
def spans : Nat → Site → List Site → Int → Int → List Nat
  | 0, _, _, _, _ => []
  | k+1, p, seen, lo, hi => steps.bind fun d =>
    let q : Site := (p.1+d.1,p.2.1+d.2.1,p.2.2+d.2.2)
    let h := q.1+q.2.1+q.2.2
    if k=0 then (if q=(0,0,0) then [(hi-lo).toNat] else [])
    else if seen.contains q then []
    else spans k q (q::seen) (min lo h) (max hi h)

def heightList (k : Nat) := spans k (0,0,0) [(0,0,0)] 0 0

theorem polygonCounts :
    (heightList 4).length = 24 ∧ (heightList 4).count 2 = 24 ∧
    (heightList 6).length = 264 ∧ (heightList 6).count 1 = 12 ∧
    (heightList 6).count 2 = 72 ∧ (heightList 6).count 3 = 180 := by native_decide

end Slab84
