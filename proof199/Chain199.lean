import Good199

namespace Series199
open PowerSeries
noncomputable section

/-- Cancellation of the two fields w at a joint. -/
theorem shift {R : Type*} [CommRing R] (w a b m n : R)
    (u : (1+w*a)*m = w+a) (v : (1+w*b)*n=w+b) :
    (1+w*a)*((1+w*b)*(1-m*n))=(1-w^2)*(1-a*b) := by
  linear_combination -((1+w*b)*n)*u-(w+a)*v

inductive Chain (w : S) : S → Prop
  | leaf : Chain w w
  | step {a m : S} (old : Chain w a) (t : ℝ) (ht : 0≤t) (lt : t≤1)
      (eq : (1+C ℝ t*(w*a))*m=w+C ℝ t*a) : Chain w m

variable {w m n : S}

theorem inject_field (hw : w^2=1-X) (hm : Chain w m) : Good (1-w*m) := by
  induction hm with
  | leaf =>
    rw [←sq,hw,sub_sub_cancel];exact goodX
  | @step a m _ t ht _ eq ih =>
    apply divideGood ht ih (g:=X) _ goodX
    linear_combination -w*eq-hw

theorem paired (hw : w^2=1-X) (hm : Chain w m) (hn : Chain w n) : Good (1-m*n) := by
  induction hm generalizing n with
  | leaf => exact inject_field hw hn
  | @step a m ha t ht lt e ih =>
    cases hn with
    | leaf => rw [mul_comm m w];exact inject_field hw (Chain.step ha t ht lt e)
    | @step b n hb u hu lu f =>
      have x1 := inject_field hw ha
      have x2 := inject_field hw hb
      have z := mulX (scaled (mul_nonneg ht hu)
        (by nlinarith [mul_nonneg (sub_nonneg.mpr lt) hu] : t*u≤1) (ih hb))
      refine divideGood hu x2 (g:=(1+C ℝ u*(w*b))*(1-m*n)) rfl ?_
      refine divideGood ht x1 ?_ z
      have hh := shift w (C ℝ t*a) (C ℝ u*b) m n
        (by convert e using 1;ring) (by convert f using 1;ring)
      rw [hw,sub_sub_cancel] at hh
      rw [map_mul]
      linear_combination hh

theorem any_bond (hw : w^2=1-X) (hm : Chain w m) (hn : Chain w n)
    {t : ℝ} (ht : 0≤t) (lt : t≤1) (F : S)
    (eq : (1+C ℝ t*(m*n))*F=(1-C ℝ t)*(1-m*n)) : Good F :=
  glue ht lt (paired hw hm hn) eq

#print axioms shift
#print axioms inject_field
#print axioms paired
#print axioms any_bond
end
end Series199
