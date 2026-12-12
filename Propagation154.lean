import Slab154
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I] {H : ℕ}
variable {t : ℝ}

def pulse (t : ℝ) (H : ℕ) (E : Finset (I × I)) (i : I) : ℕ → Mat (Site I H)
  | 0 => Z (face H i)
  | n+1 => evolve t (slab H E) (pulse t H E i n)

theorem quiet_cone (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (i : I)
    (n : ℕ) (x : Site I H) :
    (n≤x.2.val → Quiet (pulse t H E i n) (Z x)) ∧
    (region i n x → Quiet (pulse t H E i n) (P x)) := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => ZZ _ _,fun r => ZP _ _ ?_⟩
    intro e
    subst x
    rcases r with a|⟨_,a⟩
    · exact Nat.lt_irrefl _ a
    · exact a rfl
  | succ n ih =>
    have v (y : Site I H) (p : region i n y) :
        Quiet (verticalPart t (pulse t H E i n)) (Z y) :=
      vertical_Z ht ((ih y).1 (by unfold region at p; omega)) ((ih y).2 p)
    rw [pulse,evolve]
    constructor
    · intro k
      exact horizontal_Z t _ (v x (Or.inl k))
    · intro r
      have nx : region i n x := Or.inl (by unfold region at r; omega)
      refine horizontal_P ht lt _ (vertical_P t ((ih x).2 nx)) ?_
      rintro ⟨y,z⟩ e
      have k := region_gate E y z x e r
      exact ⟨v y k.1,v z k.2⟩

theorem loud_cone (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (i : I)
    (n : ℕ) (h : n≤H) :
    Loud (pulse t H E i n) (P (i,⟨n,by omega⟩)) := by
  induction n with
  | zero => exact ZP_same _
  | succ n ih =>
    let z : Site I H := (i,⟨n+1,by omega⟩)
    have a := quiet_cone ht lt E i n z
    rw [pulse]
    refine transfer_loud ht lt (a.1 (Nat.le_succ n)) (a.2 (Or.inl (Nat.lt_succ_self n)))
      (hit_prev E h i) ?_ ((quiet_cone ht lt E i n _).1 le_rfl) (ih (by omega))
    rintro ⟨x,y⟩ hx
    have p := away_gate E i h x y hx
    have v (k : Site I H) (hk : region i n k) :=
      vertical_Z ht ((quiet_cone ht lt E i n k).1 (by unfold region at hk; omega))
        ((quiet_cone ht lt E i n k).2 hk)
    exact ⟨v _ p.1,v _ p.2⟩

#print axioms quiet_cone
#print axioms loud_cone
end Contact154
