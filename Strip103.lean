import Mathlib.Tactic.Ring

namespace Strip103

-- Bilateral geometric series, after multiplication by its two denominators.
theorem run_kernel {R : Type*} [CommRing R] (u v : R) :
    (1-u)*(1-v) + u*(1-v) + v*(1-u) = 1-u*v := by ring

-- Resolvent selects an arbitrary count of separator steps.
theorem compose_kernel {R : Type*} [CommRing R] (a b s h : R)
    (hh : (a-s*b)*h=b) : a*h=b*(1+s*h) := by
  calc
    a*h = (a-s*b)*h+s*b*h := by ring
    _ = _ := by rw [hh]; ring

-- Characteristic equation for the decreasing root and the source at height zero.
theorem green_char {R : Type*} [CommRing R] (a disc y r : R)
    (hd : disc^2=a^2-4*y^2) (hr : (a+disc)*r=2*y) :
    (a+disc)*(a-2*y*r-disc)=0 := by
  calc
    _ = a^2-disc^2-2*y*((a+disc)*r) := by ring
    _ = 0 := by rw [hd,hr]; ring

theorem green_bulk {R : Type*} [CommRing R] (a y r : R) (m : ℕ)
    (hr : a*r=y*(1+r^2)) :
    a*r^(m+1)=y*(r^m+r^(m+2)) := by
  calc
    _ = (a*r)*r^m := by ring
    _ = _ := by rw [hr]; ring

-- Difference of two scalar resolvents sums squared half paths at all heights.
theorem height_sum {R : Type*} [CommRing R] (p s z : R) :
    p*(1-(s-z)*p)-p*(1-(s+z)*p)=2*z*p^2 := by ring

-- Any closed subword on one side of the marked step fits within four moves.
-- With four moves it must contain precisely the four transverse letters.
theorem local_test (x yp ym zp zm : ℕ) (hx : x=0)
    (hy : yp=ym) (hz : zp=zm) (ey : ym≤1) (ez : zm≤1)
    (used : 0<x+yp+ym+zp+zm) :
    x+yp+ym+zp+zm=2 ∨ (yp=1 ∧ ym=1 ∧ zp=1 ∧ zm=1) := by omega

-- A nonempty simple even component needs at least four steps.
theorem loop_budget (yp ym zp zm : ℕ) (hy : yp=ym) (hz : zp=zm)
    (ey : ym≤1) (ez : zm≤1) (used : 4≤yp+ym+zp+zm) :
    yp=1 ∧ ym=1 ∧ zp=1 ∧ zm=1 := by omega

theorem overlap_charge (single double edges : ℕ)
    (incidences : single+2*double=2*edges) :
    single+double=2*edges-double := by omega

end Strip103
