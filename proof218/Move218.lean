import Probe218
set_option autoImplicit false
namespace Cumulant218
variable {V R : Type} [DecidableEq V] [CommRing R]

theorem singleEdge (a b c : V) (t d : R) (F : Grade R) (f : (V→ℕ)→R)
    (h : measured F f) (e : F.E t) (u : d*(1+t*f (port a+port b))=1) :
    F.O (tilt a b t d f (port c)) := by
  apply gradeStep F t (f (port a)) (f (port b)) (f (port c))
    (f (port a+port b)) (f (port a+port c)) (f (port b+port c))
    (f (port a+port b+port c)) _ d e (h 0 a) (h 0 b) (h 0 c)
    (twoSource _ _ _ _ h) (twoSource _ _ _ _ h) (twoSource _ _ _ _ h)
    (threeSource _ _ _ _ _ h) u rfl

theorem moveEdge (n : ℕ) (a b : V) (t d : R) (F : Grade R) (f : (V→ℕ)→R)
    (h : measured F f) (e : F.E t) (u : d*(1+t*f (port a+port b))=1) :
    monitored n F (tilt a b t d f) := by
  induction n generalizing R with
  | zero => exact fun c => singleEdge _ _ _ _ _ _ _ h e u
  | succ n ih =>
    change ∀ x, monitored n F.prolong (probe x (tilt a b t d f))
    intro x
    rw [probe_tilt x a b t d f u]
    apply ih _ _ _ _ (extra x _ _ h) _ (unitAux x a b t d f u)
    exact ⟨e,0,F.o0,by simp⟩

theorem marked (a b : V) (t d : R) (F : Grade R) (f : (V→ℕ)→R)
    (h : measured F f) (e : F.E t) (u : d*(1+t*f (port a+port b))=1) :
    measured F (tilt a b t d f) := fun n => moveEdge n a b t d F f h e u

#print axioms singleEdge
#print axioms moveEdge
#print axioms marked
end Cumulant218
