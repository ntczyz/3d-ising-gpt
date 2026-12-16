import TowerMatch209
namespace Return209

theorem from_energy {S F : Type} [CommRing S] [IsDomain S] [CharZero S]
    [CommRing F] (red : S →+* F) (h2 : (2:F)=0)
    {E B l a b c d u k : S} {y : F}
    (hE : E=a+b+2*(u+l)+4*k)
    (hl : a^2+b^2+l=a+b+2*(c+d)) (hB : 2*B=E^2+E-l)
    (ha : red a^2+red a=y^4) (hb : red b^2+red b=y^6)
    (hc : red c^2+red c=y^4*red a^2) (hd : red d^2+red d=y^6*red b^2)
    (hu : red u^2+red u=y^14) :
    let A := red E
    let N := red B
    let p := p₂ A y
    let r := r₄ A N y
    A^2+A=y^4+y^6 ∧
    N^2+N=(y^4+y^6)*A+(y^4+y^6)+(y^4+y^6)^2+y^10+y^14 ∧
    p^2+p=y*(1+y)^3 ∧ r^2+r=y*(1+y)^3*p := by
  have e : red E=red a+red b := by
    rw [hE,show (4:S)=2*2 by ring]
    simp only [map_add,map_mul,map_ofNat,h2,zero_mul,add_zero]
  have f := read_digit red h2 hE hl hB
  simp only [map_add,map_mul] at f
  have first : red E^2+red E=y^4+y^6 := by
    rw [e]
    linear_combination ha+hb+(red a*red b)*h2
  have second : red B^2+red B=(y^4+y^6)*red E+(y^4+y^6)+
      (y^4+y^6)^2+y^10+y^14 := by
    rw [e,f,second_as h2 ha hb hc hd hu]
    ring
  exact ⟨first,second,quartic h2 first second⟩

theorem recover {F : Type} [Field F] {A B l e : F}
    (h : B^2+B=l*A+e) (hl : l≠0) : A=(B^2+B-e)/l := by
  rw [h,add_sub_cancel_right,mul_comm,mul_div_cancel_right₀ _ hl]

#print axioms from_energy
#print axioms recover
end Return209
