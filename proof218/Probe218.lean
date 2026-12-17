import Parity218
set_option autoImplicit false
namespace Cumulant218
variable {V R : Type} [DecidableEq V] [CommRing R]

def port (a b : V) : ℕ := if a=b then 1 else 0

def probe (x : V) (f : (V→ℕ)→R) (s : V→ℕ) : Jet R :=
  ⟨f s,f (port x+s)-f (port x)*f s⟩

def tilt (a b : V) (t d : R) (f : (V→ℕ)→R) (s : V→ℕ) : R :=
  d*(f s+t*f (port a+port b+s))

def auxInv (x a b : V) (f : (V→ℕ)→R) (t d : R) : Jet R :=
  ⟨d,-d*d*(t*(probe x f (port a+port b)).top)⟩

theorem unitAux (x a b : V) (t d : R) (f : (V→ℕ)→R)
    (u : d*(1+t*f (port a+port b))=1) :
    auxInv x a b f t d*(1+(⟨t,0⟩ : Jet R)*probe x f (port a+port b))=1 := by
  have h : 1+(⟨t,0⟩ : Jet R)*probe x f (port a+port b) =
      ⟨1+t*f (port a+port b),t*(probe x f (port a+port b)).top⟩ := by
    apply extJet <;> simp [probe]
  rw [h]
  exact lift_unit _ _ _ u

theorem probe_tilt (x a b : V) (t d : R) (f : (V→ℕ)→R)
    (u : d*(1+t*f (port a+port b))=1) :
    probe x (tilt a b t d f) =
      tilt a b ⟨t,0⟩ (auxInv x a b f t d) (probe x f) := by
  funext s
  apply extJet
  · rfl
  · simp only [probe,tilt,auxInv,top_add,top_mul,val_add,val_mul,zero_mul,add_zero]
    rw [add_comm (port x) (port a+port b),
        add_left_comm (port x) (port a+port b) s]
    linear_combination -f (port x)*d*(f s+t*f (port a+port b+s))*u

def monitored {S : Type} [CommRing S] (n : ℕ) (F : Grade S) (f : (V→ℕ)→S) : Prop :=
  match n with
  | 0 => ∀ c, F.O (f (port c))
  | n+1 => ∀ x, monitored n F.prolong (probe x f)

def measured (F : Grade R) (f : (V→ℕ)→R) : Prop := ∀n,monitored n F f

theorem extra (x : V) (F : Grade R) (f : (V→ℕ)→R) (h : measured F f) :
    measured F.prolong (probe x f) := by
  intro n
  exact h (n+1) x

theorem twoSource (x y : V) (F : Grade R) (f : (V→ℕ)→R) (h : measured F f) :
    F.E (f (port x+port y)-f (port x)*f (port y)) :=
  ((extra x _ _ h) 0 y).2

theorem threeSource (x y z : V) (F : Grade R) (f : (V→ℕ)→R) (h : measured F f) :
    ∃v,F.O v ∧ f (port x+port y+port z)-f (port x)*f (port y+port z)-
      f (port y)*f (port x+port z)-f (port x+port y)*f (port z)+
      2*f (port x)*f (port y)*f (port z)=2*v := by
  have q := twoSource y z _ _ (extra x _ _ h)
  obtain ⟨v,t,u⟩ := q.2
  refine ⟨v,t,?_⟩
  rw [←u]
  simp only [probe,top_sub,top_mul,add_assoc (port x) (port y) (port z)]
  ring

#print axioms unitAux
#print axioms probe_tilt
#print axioms extra
#print axioms twoSource
#print axioms threeSource
end Cumulant218
