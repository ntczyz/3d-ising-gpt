import Leading219
set_option autoImplicit false
namespace Port219
variable {R : Type} [CommRing R]
variable (t : R) (w : ℕ) (J : R→R)

def usable : Prop := ∀x:R,t ∣ x → J (1+x)*(1+x)=1
def merge (x y : R) := J (1+x*y)*(x+y)
def rungSeries : List R → R
  | [] => 0
  | a::l => merge J (t^w*a) (t^2*rungSeries l)

theorem rungFactor (l : List R) : t^w ∣ rungSeries t w J l := by
  induction l with
  | nil => exact dvd_zero _
  | cons a l ih =>
    rw [rungSeries,merge]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)) _

theorem mergeLead (d : ℕ) (x y u v a b : R) (unit : usable t J)
    (hx : t ∣ x) (hy : t ∣ y) (hu : t ∣ u) (hv : t ∣ v)
    (h : leading t d x u a) (k : leading t d y v b) :
    leading t d (merge J x y) (merge J u v) (a+b) :=
  leadParallel _ _ _ _ _ _ _ _ _ _ hx hy hu hv
    (unit _ (dvd_mul_of_dvd_left hx _)) (unit _ (dvd_mul_of_dvd_left hu _)) h k

theorem rungLead (s l u : List R) (a b : R) (unit : usable t J) (pos : 1≤w) :
    leading t (w+2*s.length) (rungSeries t w J (s++a::l))
      (rungSeries t w J (s++b::u)) (b-a) := by
  have hw : ∀z:R,t∣t^w*z := by
    intro z
    have h : t∣t^w := by simpa only [pow_one] using pow_dvd_pow t pos
    exact dvd_mul_of_dvd_left h _
  have ht : ∀z:R,t∣t^2*z := by intro z; rw [sq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  induction s with
  | nil =>
    have step : leading t w (t^2*rungSeries t w J l) (t^2*rungSeries t w J u) 0 := by
      obtain ⟨p,hp⟩ := rungFactor t w J l
      obtain ⟨q,hq⟩ := rungFactor t w J u
      exact ⟨q-p,by rw [hp,hq];ring⟩
    simp only [List.nil_append,List.length_nil,mul_zero,add_zero,rungSeries]
    simpa only [add_zero] using mergeLead t J _ _ _ _ _ _ _ unit
      (hw a) (ht _) (hw b) (ht _) (lead_edge t a b w) step
  | cons c s ih =>
    simp only [List.cons_append,List.length_cons,rungSeries]
    rw [show w+2*(s.length+1)=w+2*s.length+2 by omega]
    simpa only [zero_add] using mergeLead t J _ _ _ _ _ _ _ unit
      (hw c) (ht _) (hw c) (ht _) (lead_zero _ _ _) (leadDelay _ _ _ _ _ 2 ih)

#print axioms rungFactor
#print axioms mergeLead
#print axioms rungLead
end Port219
