import Taylor206
import Tower206

namespace Cubic206
open Finset PowerSeries
open scoped BigOperators
noncomputable section
variable {K R : Type} [Field K] [Field R] [Algebra K R]

/-- Smallest family containing the coordinate at weight 1 and the
    normalized Hasse derivatives at their orders. In characteristic two
    this is exactly the binary linear span of the weighted monomials. -/
def words (z : R) (g : ℕ → R) : Cost R where
  W n := {x | ∀ C : Cost R, z ∈ C.W 1 → (∀ i, g i ∈ C.W i) → x ∈ C.W n}
  mono := by intro a b h x hx C hy hg; exact C.mono h (hx C hy hg)
  zero := fun n C _ _ => C.zero n
  one := fun C _ _ => C.one
  add := by intro a x y hx hy C hz hg; exact C.add (hx C hz hg) (hy C hz hg)
  mul := by intro a b x y hx hy C hz hg; exact C.mul (hx C hz hg) (hy C hz hg)

theorem words_coord (z : R) (g : ℕ → R) : z ∈ (words z g).W 1 :=
  fun _ hz _ => hz

theorem words_g (z : R) (g : ℕ → R) (i : ℕ) : g i ∈ (words z g).W i :=
  fun _ _ hg => hg i

/-- Coefficients of (v/(1+y v))^i before the final y-power.
    The column i=0 has no off-diagonal entries. -/
def tri (n i : ℕ) := if i = 0 then 0 else Nat.choose (n-1) (i-1)

/-- Explicit Taylor identities. z here is evaluated at y/(1+y).
    B_i is a_i(J)(z), g_i is a_i(G mod 2)(z) and
    H(v) is f(y+y(1+y)v)/f(y). The coordinate z is still variable. -/
structure Link (T : Tower K R) where
  z : R
  coord : z*(1+T.y) = T.y
  B : ℕ → R
  g : ℕ → R
  H : PowerSeries R
  frob : ∀ i, g (4*i) = (B i)^4
  rest : ∀ j, ¬4 ∣ j → g j = 0
  unit : constantCoeff R H = 1
  mobius : ∀ j, coeff R j H = z^j*B j +
    ∑ i ∈ range j, tri j i • (T.y^(j-i) * (z^i*B i))
  jet : ∀ j, T.S j = coeff R j (H^7)

namespace Link
variable {T : Tower K R} (L : Link T)

theorem reverse : T.y*(1+L.z) = L.z := by
  calc
    _ = L.z*(1+T.y) + T.y*L.z := by rw [L.coord]; ring
    _ = L.z := by rw [mul_add,mul_one,add_assoc,mul_comm T.y,T.char2,add_zero]

theorem nz (L : Link T) : 1+T.y ≠ 0 := by
  intro h
  have he := L.coord
  rw [h,mul_zero] at he
  exact T.y0 he.symm

theorem nz' : 1+L.z ≠ 0 := by
  intro h
  have he := L.reverse
  rw [h,mul_zero] at he
  rw [←he,add_zero] at h
  exact one_ne_zero h

theorem tail (C : Cost R) (hy : T.y ∈ C.W 1) {j : ℕ}
    (h : ∀ i < j, L.z^i * L.B i ∈ C.W i) :
    ∑ i ∈ range j, tri j i • (T.y^(j-i) * (L.z^i*L.B i)) ∈ C.W j := by
  apply C.sum_mem
  intro i hi
  exact C.nsmul (C.mono (by omega : (j-i)*1+i ≤ j) (C.mul (C.power hy _) (h i hi))) _

theorem forward (C : Cost R) (hy : T.y ∈ C.W 1)
    (h : ∀ i, L.z^i * L.B i ∈ C.W i) : T.Fits C := by
  have ht (i) : coeff R i L.H ∈ C.W i := by
    rw [L.mobius]
    exact C.add (h i) (L.tail C hy (fun k _ => h k))
  refine ⟨hy,fun j => ?_⟩
  rw [L.jet]
  exact C.mono (by omega : j ≤ 3*j) (C.pow_coeff (fun i _ => ht i) 7)

theorem backward (C : Cost R) (hy : T.y ∈ C.W 1) (h : ∀ j, T.S j ∈ C.W j) :
    ∀ i, L.z^i * L.B i ∈ C.W i := by
  have ht := C.seven_inverse T.char2 L.unit (fun i => L.jet i ▸ h i)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hs := ht j
    rw [L.mobius] at hs
    simpa only [add_assoc,T.char2,add_zero] using C.add hs (L.tail C hy ih)

#print axioms reverse
#print axioms forward
#print axioms backward
end Link
end
end Cubic206
