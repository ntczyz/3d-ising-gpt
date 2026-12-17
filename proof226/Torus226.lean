import Product226
set_option autoImplicit false
namespace Infra226
open Finset Real Field223
noncomputable section
abbrev Site (n : ℕ) := (ZMod (2*n)×ZMod (2*n))×ZMod (2*n)
abbrev Half (n : ℕ) := (Fin n×ZMod (2*n))×ZMod (2*n)
variable {n : ℕ} [NeZero n]

def square (n : ℕ) [NeZero n] (K : ℝ) := box (cycle (n:=n) K) (cycle (n:=n) K)
def torus (n : ℕ) [NeZero n] (K : ℝ) := box (square n K) (cycle (n:=n) K)

theorem geo3 (K : ℝ) : IsReflective (torus n K) (Half n) := by
  have g := cycleReflect (n:=n) K
  have y : IsReflective (square n K) (Fin n×ZMod (2*n)) :=
    boxGeo _ _ g g (Equiv.refl _) (Equiv.refl _)
  exact boxGeo _ _ y g (Equiv.refl _) (Equiv.prodAssoc _ _ _)

theorem torusIR (K h m : ℝ) (f : 0<K) (p : 0<m) (g : 0<h)
    (mu : mean univ (torus n K) (ray h (fun _=>1)) (fun _=>1)=
      (Fintype.card (Site n):ℝ)*m)
    (u : Site n→ℝ) (ω : ℝ) (s : 0≤ω) (e : ∀i,lap (torus n K) u i=ω*u i) :
    (h/m+ω)*variance univ (torus n K) (ray h (fun _=>1)) u≤∑i,(u i)^2 := by
  have y := cycleNonneg (n:=n) K f.le
  have l := cycleConn (n:=n) K f
  have a := boxPos _ _ y y
  have c := boxConn _ _ y y l l
  exact fullIR _ (boxPos _ _ a y) (geo3 K) (boxConn _ _ a y c l) m h p g mu u ω s e

#print axioms geo3
#print axioms torusIR
end
end Infra226
