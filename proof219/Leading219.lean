import Wire219
set_option autoImplicit false
namespace Port219
variable {R : Type} [CommRing R]

def leading (t : R) (d : ℕ) (x y a : R) : Prop :=
  ∃b,y-x=t^d*(a+t^2*b)

theorem lead_zero (t : R) (d : ℕ) (x : R) : leading t d x x 0 :=
  ⟨0,by ring⟩

theorem lead_edge (t x y : R) (d : ℕ) : leading t d (t^d*x) (t^d*y) (y-x) :=
  ⟨0,by ring⟩

theorem leadDelay (t x y a : R) (d l : ℕ) (h : leading t d x y a) :
    leading t (d+l) (t^l*x) (t^l*y) a := by
  obtain ⟨b,h⟩ := h
  refine ⟨b,?_⟩
  rw [←mul_sub,h,pow_add]
  ring

theorem leadUnit (t x y a P : R) (d : ℕ) (h : leading t d x y a)
    (v : ∃w,P=1+t^2*w) : leading t d (P*x) (P*y) a := by
  obtain ⟨b,h⟩ := h
  obtain ⟨w,rfl⟩ := v
  refine ⟨b+w*(a+t^2*b),?_⟩
  rw [←mul_sub,h]
  ring

theorem leadAdd (t x y z w a b : R) (d : ℕ)
    (p : leading t d x y a) (q : leading t d z w b) :
    leading t d (x+z) (y+w) (a+b) := by
  obtain ⟨u,h⟩ := p
  obtain ⟨v,k⟩ := q
  refine ⟨u+v,?_⟩
  linear_combination h+k

theorem leadInverse (t x y p : R) (u : t ∣ x) (v : t ∣ y)
    (h : p*(1+x*y)=1) : ∃w,p=1+t^2*w := by
  obtain ⟨a,rfl⟩ := u
  obtain ⟨b,rfl⟩ := v
  refine ⟨-(p*a*b),?_⟩
  linear_combination h

theorem leadMinus (t x y : R) (u : t ∣ x) (v : t ∣ y) : ∃w,1-x*y=1+t^2*w := by
  obtain ⟨a,rfl⟩ := u
  obtain ⟨b,rfl⟩ := v
  exact ⟨-(a*b),by ring⟩

theorem leadParallel (t x y u v a b p q : R) (d : ℕ)
    (hx : t ∣ x) (hy : t ∣ y) (hu : t ∣ u) (hv : t ∣ v)
    (h : p*(1+x*y)=1) (k : q*(1+u*v)=1)
    (j : leading t d x u a) (l : leading t d y v b) :
    leading t d (p*(x+y)) (q*(u+v)) (a+b) := by
  have e := leadUnit _ _ _ _ _ _ j (leadMinus _ _ _ hy hv)
  have f := leadUnit _ _ _ _ _ _ l (leadMinus _ _ _ hx hu)
  have g := leadAdd _ _ _ _ _ _ _ _ e f
  have i := leadUnit _ _ _ _ _ _ g (leadInverse _ _ _ _ hu hv k)
  obtain ⟨w,W⟩ := leadUnit _ _ _ _ _ _ i (leadInverse _ _ _ _ hx hy h)
  refine ⟨w,?_⟩
  rw [doubleChange _ _ _ _ _ _ h k,←W]
  ring

#print axioms lead_zero
#print axioms lead_edge
#print axioms leadDelay
#print axioms leadUnit
#print axioms leadAdd
#print axioms leadInverse
#print axioms leadMinus
#print axioms leadParallel
end Port219
