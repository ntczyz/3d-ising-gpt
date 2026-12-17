import Grade218
set_option autoImplicit false
namespace Cumulant218
variable {R : Type} [CommRing R]

theorem parityStep (F : Grade R) (t a b c p q r v g d : R)
    (ht : F.E t) (ha : F.O a) (hb : F.O b) (hc : F.O c)
    (hp : F.E p) (hq : F.E q) (hr : F.E r) (hv : F.O v)
    (h : d*(1+t*(p+a*b))=1) (k : (1+t*(p+a*b))*(g-c)=t*(2*v+q*b+r*a)) :
    F.O g := by
  let D := 1+t*(p+a*b)
  let U := 1+t*p
  have e : F.E U := F.eadd F.e1 (F.ee ht hp)
  have s : F.E (D*D) := by
    rw [show D*D=U*U+U*t*(2*a*b)+t*t*(a*a*(b*b)) by dsimp only [D,U];ring]
    exact F.eadd (F.eadd (F.ee e e) (F.ee (F.ee e ht) (F.pair ha hb)))
      (F.ee (F.ee ht ht) (F.ee (F.sym ha) (F.sym hb)))
  have inv : F.E (d*d) := by
    apply F.unit s
    rw [show d*d*(D*D)=(d*D)*(d*D) by ring]
    change d*D=1 at h
    rw [h,one_mul]
  have m : F.O (D*(2*v+q*b+r*a)) := by
    rw [show D*(2*v+q*b+r*a)=U*((v+v)+q*b+r*a)+
      t*((2*a*b)*v+q*(b*b)*a+r*(a*a)*b) by dsimp only [D,U];ring]
    exact F.oadd
      (F.eo e (F.oadd (F.oadd (F.oadd hv hv) (F.eo hq hb)) (F.eo hr ha)))
      (F.eo ht (F.oadd
       (F.oadd (F.eo (F.pair ha hb) hv) (F.eo (F.ee hq (F.sym hb)) ha))
       (F.eo (F.ee hr (F.sym ha)) hb)))
  have j := F.eo inv (F.eo ht m)
  change D*(g-c)=_ at k
  rw [←mul_left_comm D t _,←k,show
    d*d*(D*(D*(g-c)))=(d*D)*(d*D)*(g-c) by ring] at j
  change d*D=1 at h
  rw [h,one_mul,one_mul] at j
  simpa using F.oadd j hc

theorem gradeStep (F : Grade R) (t a b c p q r f g d : R)
    (ht : F.E t) (ha : F.O a) (hb : F.O b) (hc : F.O c)
    (hp : F.E (p-a*b)) (hq : F.E (q-a*c)) (hr : F.E (r-b*c))
    (hv : ∃v, F.O v ∧ f-a*r-b*q-p*c+2*a*b*c=2*v)
    (h : d*(1+t*p)=1) (k : g=d*(c+t*f)) : F.O g := by
  obtain ⟨v,w,e⟩ := hv
  apply parityStep F t a b c (p-a*b) (q-a*c) (r-b*c) v g d ht ha hb hc hp hq hr w
  · rwa [sub_add_cancel]
  · rw [sub_add_cancel,k,←e]
    linear_combination (c+t*f)*h

#print axioms parityStep
#print axioms gradeStep
end Cumulant218
