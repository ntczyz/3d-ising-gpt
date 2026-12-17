import Probe218
set_option autoImplicit false
namespace Cumulant218
variable {V R : Type} [DecidableEq V] [CommRing R]

def IndependentMom (f : (V→ℕ)→R) : Prop :=
  f 0=1 ∧ ∀ x : V, ∀s, f (port x+port x+s)=f s ∧
  (s x%2=0 → f (port x+s)=f (port x)*f s) ∧
  (s x%2=1 → f s=f (port x)*f (port x+s))

noncomputable def initial (V R : Type) [CommRing R] (s : V→ℕ) : R := by
  classical
  exact if ∀ x,s x % 2 = 0 then 1 else 0

theorem initialInd : IndependentMom (initial V R) := by
  classical
  refine ⟨by simp [initial],?_⟩
  intro x s
  have z : initial V R (port x)=0 := by
    have j : ¬∀ y,port x y % 2=0 := fun k => by simpa [port] using k x
    exact if_neg j
  have p : (∀ y,(port x+port x+s) y % 2=0) ↔ ∀y,s y % 2=0 := by
    simp only [Pi.add_apply]
    apply forall_congr'
    intro y
    by_cases h : x=y
    · simp [port,h]
    · simp [port,h]
  refine ⟨by simp only [initial,p],?_,?_⟩
  · intro e
    have j : ¬∀ y,(port x+s) y % 2=0 := by
      intro j
      specialize j x
      simp [port] at j
      omega
    rw [z,zero_mul]
    exact if_neg j
  · intro e
    have j : ¬∀ y,s y % 2=0 := by
      intro j
      specialize j x
      omega
    rw [z,zero_mul]
    exact if_neg j

theorem keepIndependent (x : V) (f : (V→ℕ)→R) (h : IndependentMom f) :
    IndependentMom (probe x f) := by
  refine ⟨?_,?_⟩
  · apply extJet <;> simp [probe,h.1]
  intro y s
  have a := h.2 y s
  have b := h.2 y (port x+s)
  refine ⟨?_,?_⟩
  · apply extJet
    · exact a.1
    · simp only [probe,add_left_comm (port x) (port y+port y) s,a.1,b.1]
  by_cases xy : x=y
  · subst y
    have v := (h.2 x (0 : V→ℕ)).1
    rw [add_zero,h.1] at v
    constructor
    · intro e
      apply extJet
      · exact a.2.1 e
      simp only [probe,top_mul,←add_assoc (port x) (port x) s,a.1,v,a.2.1 e]
      ring
    · intro e
      apply extJet
      · exact a.2.2 e
      simp only [probe,top_mul,←add_assoc (port x) (port x) s,a.1,v,a.2.2 e]
      ring
  have r : f (port x+port y)=f (port x)*f (port y) :=
    (h.2 x (port y)).2.1 (by simp [port,Ne.symm xy])
  have t : (port x+s) y=s y := by simp [port,xy]
  constructor
  · intro e
    have q := b.2.1 (by rw [t];exact e)
    apply extJet
    · exact a.2.1 e
    simp only [probe,top_mul,r,add_left_comm (port x) (port y) s,q,a.2.1 e]
    ring
  · intro e
    have q := b.2.2 (by rw [t];exact e)
    apply extJet
    · exact a.2.2 e
    simp only [probe,top_mul,r,add_left_comm (port x) (port y) s,q,a.2.2 e]
    ring

theorem observeIndependent (n : ℕ) (f : (V→ℕ)→R) (F : Grade R)
    (h : IndependentMom f) (e : ∀ x, F.O (f (port x))) : monitored n F f := by
  induction n generalizing R with
  | zero => exact e
  | succ n ih =>
    change ∀x, monitored n F.prolong (probe x f)
    intro x
    apply ih _ _ (keepIndependent x f h)
    intro y
    refine ⟨e y,?_⟩
    change F.E (f (port x+port y)-f (port x)*f (port y))
    by_cases j : x=y
    · subst y
      have v := (h.2 x 0).1
      rw [add_zero,h.1] at v
      rw [v,sub_eq_add_neg]
      exact F.eadd F.e1 (F.eneg (F.sym (e x)))
    rw [(h.2 x (port y)).2.1 (by simp [port,Ne.symm j]),sub_self]
    exact F.e0

theorem initialMeasured : measured (Grade.plain R) (initial V R) := by
  intro n
  apply observeIndependent _ _ _ initialInd
  intro x
  classical
  exact if_neg (show ¬∀ y,port x y % 2=0 from fun k => by simpa [port] using k x)

#print axioms initialInd
#print axioms keepIndependent
#print axioms observeIndependent
#print axioms initialMeasured
end Cumulant218
