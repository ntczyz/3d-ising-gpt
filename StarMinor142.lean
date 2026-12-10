import PrismMinor125

namespace StarMinor142
open PrismMinor125

abbrev Site := Fin 4 × Fin 3
abbrev CubicSite := ℤ × ℤ × ℤ

/-- The centre is zero. Each nonzero site is one of the three arms. -/
def star (a b : Fin 4) := a ≠ b ∧ (a = 0 ∨ b = 0)
abbrev tube := prism star

def place (p : Site) : CubicSite :=
  (if p.1=1 then 1 else if p.1=2 then -1 else 0,
   if p.1=3 then 1 else 0, Int.ofNat p.2.val)

def nearest (p q : CubicSite) : Prop :=
  (p.1-q.1).natAbs+(p.2.1-q.2.1).natAbs+(p.2.2-q.2.2).natAbs = 1

instance (p q : Site) : Decidable (tube p q) := by unfold tube prism star; infer_instance
instance (p q : CubicSite) : Decidable (nearest p q) := by unfold nearest; infer_instance

theorem site_injection : Function.Injective place := by
  have check : ∀ (a b : Fin 4) (i j : Fin 3),
      place (a,i) = place (b,j) → (a,i) = (b,j) := by decide
  rintro ⟨a,i⟩ ⟨b,j⟩
  exact check a b i j

/-- All pairs of physical positions have exactly the prescribed adjacency. -/
theorem actual_edges : ∀ p q : Site, tube p q ↔ nearest (place p) (place q) := by
  have check : ∀ (a b : Fin 4) (i j : Fin 3),
      tube (a,i) (b,j) ↔ nearest (place (a,i)) (place (b,j)) := by decide
  rintro ⟨a,i⟩ ⟨b,j⟩
  exact check a b i j

def model : K33Model tube :=
  branchMinor star 0 Fin.succ (Fin.succ_injective 3)
    (by intro j; exact (Fin.succ_ne_zero j).symm)
    (by intro j; exact ⟨(Fin.succ_ne_zero j).symm, Or.inl rfl⟩)

theorem disjoint (i j : Bool × Fin 3) (s : Site)
    (hi : model.member i s) (hj : model.member j s) : i=j :=
  model.disjoint i j s hi hj

theorem connected (i : Bool × Fin 3) (p q : Site)
    (hp : model.member i p) (hq : model.member i q) :
    Relation.ReflTransGen
      (fun s v => model.member i s ∧ model.member i v ∧ tube s v) p q :=
  model.connectedSet i p q hp hq

/-- For every ordered pair of a centre-layer and arm, this particular
horizontal nearest-neighbour bond joins their two branch sets. -/
theorem nine_bonds (i j : Fin 3) :
    model.member (false,i) (0,i) ∧ model.member (true,j) (j.succ,i) ∧
    nearest (place (0,i)) (place (j.succ,i)) := by
  exact ⟨rfl,rfl,(actual_edges _ _).mp (Or.inl ⟨rfl,(Fin.succ_ne_zero j).symm,Or.inl rfl⟩)⟩

#print axioms site_injection
#print axioms actual_edges
#print axioms model
#print axioms disjoint
#print axioms connected
#print axioms nine_bonds
end StarMinor142
