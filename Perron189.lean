import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A posteriori certificate for a strictly positive transfer kernel.
All estimates are on finite sets. We use the exact row sums computed
with a positive trial vector. Neither trial nor eigenvector is assumed
equal to a normalized vector returned by numerical software. -/
namespace Perron189
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

theorem spread (p q w z : I → ℝ) {e l : ℝ}
    (pn : ∑ i,p i=1) (qn : ∑ i,q i=1) (wn : ∑ i,w i=1)
    (hp : ∀ i,e*w i≤p i) (hq : ∀ i,e*w i≤q i)
    (lo : ∀ i,l≤z i) (hi : ∀ i,z i≤1) :
    (∑ i,p i*z i)-(∑ i,q i*z i) ≤ (1-e)*(1-l) := by
  have h : ∑ i,(p i*z i-q i*z i) ≤ ∑ i, ((p i-e*w i)-(q i-e*w i)*l) := by
    refine sum_le_sum ?_
    intro i _
    have a := mul_nonneg (sub_nonneg.mpr (hp i)) (sub_nonneg.mpr (hi i))
    have b := mul_nonneg (sub_nonneg.mpr (hq i)) (sub_nonneg.mpr (lo i))
    linarith
  simp only [sum_sub_distrib,←mul_sum,←sum_mul,pn,qn,wn] at h
  linarith

theorem common (a b : ℝ) (u : I → ℝ) (W : I → I → ℝ)
    (ha : 0<a) (hb : 0<b) (hu : ∀ i,0<u i) (i j : I)
    (l : ∀ x y,a≤W x y) (h : ∀ x y,W x y≤b) :
    a/b*(u j/(∑ y,u y)) ≤ W i j*u j/(∑ y,W i y*u y) := by
  have ne : (univ : Finset I).Nonempty := ⟨i,mem_univ _⟩
  have hp : 0<∑ y,u y := sum_pos (fun y _ => hu y) ne
  have hw : 0<∑ y,W i y*u y :=
    sum_pos (fun y _ => mul_pos (ha.trans_le (l i y)) (hu y)) ne
  have t : (∑ y,W i y*u y) ≤ b*(∑ y,u y) := by
    rw [mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h i y) (hu y).le
  rw [div_mul_div_comm,div_le_div_iff (mul_pos hb hp) hw]
  have i1 := mul_le_mul_of_nonneg_left t (mul_pos ha (hu j)).le
  have i2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (l i j) (hu j).le) (mul_pos hb hp).le
  exact i1.trans i2

theorem residual {d D e l lam px py rx ry : ℝ}
    (dpos : 0<d) (epos : 0<e)
    (low : 0<l) (high : l≤1)
    (weight : d≤ry) (top : rx≤D)
    (x : 0≤px) (amax : px≤1) (amin : l≤py)
    (small : px-py≤(1-e)*(1-l))
    (eq1 : lam=rx*px) (eq2 : lam*l=ry*py) (gap : d≤D) :
    1-l≤(D/d-1)/e := by
  have y : 0<py := low.trans_le amin
  have bound : d≤lam := by
    apply le_of_mul_le_mul_right _ low
    rw [eq2]
    exact (mul_le_mul_of_nonneg_left amin dpos.le).trans (mul_le_mul_of_nonneg_right weight y.le)
  have t := mul_le_mul_of_nonneg_right top x
  have u := mul_le_mul_of_nonneg_right weight y.le
  have v := mul_le_mul_of_nonneg_left amax (sub_nonneg.mpr gap)
  have s := mul_le_mul_of_nonneg_left small dpos.le
  have r := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr high)
  rw [le_div_iff epos,le_sub_iff_add_le,le_div_iff dpos]
  linarith

theorem weighted {r u c : ℝ} (den : 0<r) (num : 0<u)
    (v w : I → ℝ) (base : ∀ i,0≤w i) (a b : ℝ)
    (ha : 0≤a) (hb : 0<b) (lo : ∀ i,a*w i≤v i)
    (hi : ∀ i,v i≤b*w i) (sv : ∑ i,v i=u) (sw : ∑ i,w i=r)
    (hc : c=a/b) (i : I) : c*(w i/r) ≤ v i/u := by
  have h : u≤b*r := by
    rw [←sv,←sw,mul_sum]
    exact sum_le_sum (fun j _ => hi j)
  rw [hc,div_mul_div_comm,div_le_div_iff (mul_pos hb den) num]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg ha (base i))).trans
    (mul_le_mul_of_nonneg_right (lo i) (mul_pos hb den).le)

theorem variation (p q g : I → ℝ) {c : ℝ} (hc : c≤1)
    (pn : ∑ i,p i=1) (qn : ∑ i,q i=1)
    (base : ∀ i,0≤q i) (lower : ∀ i,c*q i≤p i)
    (obs : ∀ i, |g i|≤1) :
    |(∑ i,p i*g i)-(∑ i,q i*g i)|≤2*(1-c) := by
  rw [←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ i, ((p i-c*q i)+(1-c)*q i) := by
      refine sum_le_sum ?_
      intro i _
      rw [←sub_mul,abs_mul]
      apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (obs i))
      apply abs_le.mpr
      have h := lower i
      have f := mul_nonneg (sub_nonneg.mpr hc) (base i)
      constructor <;> linarith
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,pn,qn]; ring

#print axioms spread
#print axioms common
#print axioms residual
#print axioms weighted
#print axioms variation
end
end Perron189
