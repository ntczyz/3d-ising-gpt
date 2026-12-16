import Site200

namespace Rails200
open PowerSeries Series199 Site200
noncomputable section

/-- Average the two new spins with the unperturbed field first.
The old spins x and y may be arbitrarily dependent. -/
theorem point {R : Type*} [CommRing R] (w t u x y : R) :
    (1+t*w*x)*(1+u*w*y)-(w+t*x)*(w+u*y) =
    (1-w^2)*(1-t*u*x*y) := by ring

theorem old_pair {R : Type*} [CommRing R] (w t u a b g : R) :
    (1+t*w*a+u*w*b+t*u*w^2*g)-(w^2+w*t*a+w*u*b+t*u*g) =
    (1-w^2)*(1-t*u*g) := by ring

theorem sequential {R : Type*} [CommRing R] (w t u a b c g : R)
    (h : (1+t*(w*a))*c=b+t*w*g) :
    (1+t*(w*a))*(1+u*(w*c)) = 1+t*w*a+u*w*b+t*u*w^2*g := by
  linear_combination u*w*h

/-- c is the magnetization of the second old site between the two additions. -/
structure Move (w F G : S) where
  a : S
  b : S
  c : S
  t : ℝ
  u : ℝ
  ht : 0≤t ∧ t≤1
  hu : 0≤u ∧ u≤1
  ma : Spectral w a
  mc : Spectral w c
  mid : (1+C ℝ t*(w*a))*c=b+C ℝ t*w*(1-F)
  joint : (1+C ℝ t*w*a+C ℝ u*w*b+C ℝ t*C ℝ u*w^2*(1-F))*(1-G) =
      w^2+w*C ℝ t*a+w*C ℝ u*b+C ℝ t*C ℝ u*(1-F)

theorem lift_good {w F G : S} (hw : w^2=1-X) (h : Good F)
    (M : Move w F G) : Good G := by
  obtain ⟨a,b,c,t,u,⟨ht,lt⟩,⟨hu,lu⟩,ma,mc,mid,joint⟩ := M
  have s : Good (1-(1-F)) := by simpa using h
  have r : t*u≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr lt) hu]
  have pos := mulX (scaled (mul_nonneg ht hu) r s)
  refine divideGood hu (site hw mc) (g:=(1+C ℝ u*(w*c))*G) rfl ?_
  refine divideGood ht (site hw ma) ?_ pos
  rw [←mul_assoc,sequential w _ _ a b c _ mid,map_mul]
  have j := old_pair w (C ℝ t) (C ℝ u) a b (1-F)
  rw [hw,sub_sub_cancel] at j
  rw [hw] at joint ⊢
  linear_combination j - joint

/-- The initial observable may come from any graph with known nonnegative
coefficients. Each step permits a new plaquette and variable side weights. -/
inductive Rail (w : S) : S → Prop
  | start {F} (h : Good F) : Rail w F
  | grow {F G} (h : Rail w F) (M : Move w F G) : Rail w G
  | rung {F G} (h : Rail w F) (v : ℝ) (hv : 0≤v) (lv : v≤1)
      (eq : (1+C ℝ v*(1-F))*G=(1-C ℝ v)*F) : Rail w G

theorem all {w D : S} (hw : w^2=1-X) (p : Rail w D) : Good D := by
  induction p with
  | start h => exact h
  | grow _ m ih => exact lift_good hw ih m
  | @rung f g _ v hv lv eq ih =>
    have a : Good (1-(1-f)) := by simpa using ih
    refine divideGood hv a eq ?_
    have b : NN (1-C ℝ v) := by simpa using con (sub_nonneg.mpr lv)
    exact ⟨mul b ih.1,by rw [map_mul,ih.2,mul_zero]⟩

#print axioms point
#print axioms old_pair
#print axioms sequential
#print axioms lift_good
#print axioms all
end
end Rails200
