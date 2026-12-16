import Binary206
import Equation207
import Lift207

namespace Joint207
open Grade194 Tower194 Cubic206
noncomputable section

variable {K R S A E : Type} [Field K] [Field R] [Algebra K R]
    [Field S] [CommRing A] [Field E] [CharZero E]
    [Algebra R S]

/-- A is the ring of integral power series. E is the corresponding
    characteristic-zero Laurent field. S contains the binary series.
    R is the algebraic union of the derivative fields.
    All normalized derivatives reduce into R. The extra unit need not. -/
structure Bridge {T : Tower K R} (L : Link T) (J : Germ E) (A S : Type)
    [CommRing A] [Field S] [Algebra R S] where
  emb : A →+* E
  inj : Function.Injective emb
  red : A →+* S
  coord : A
  unit : A
  jet : ℕ → A
  ez : emb coord = J.z
  eG : emb unit = J.G
  ea : ∀ j, emb (jet j) = J.a j
  rz : red coord = algebraMap R S L.z
  ra : ∀ j, red (jet j) = algebraMap R S (L.g j)
  free : LinearIndependent R (fun i : ℕ => (red unit)^i)

variable {T : Tower K R} {L : Link T} {J : Germ E} {r : ℕ}
namespace Bridge
variable (M : Bridge L J A S) (H : Equation J r)

def lifted : Cost R where
  W m := {x | ∃ a : A, M.red a = algebraMap R S x ∧ M.emb a ∈ H.B.atN (m*(2*r+3))}
  mono := by
    intro i j h x hx
    obtain ⟨a,ha,hb⟩ := hx
    exact ⟨a,ha,H.B.mono (Nat.mul_le_mul_right _ h) hb⟩
  zero := by
    intro n
    exact ⟨0,by simp,by rw [map_zero];exact (H.B.atN _).zero_mem⟩
  one := by
    exact ⟨1,by simp,by rw [map_one];exact H.B.one _⟩
  add := by
    intro n a b ha hb
    obtain ⟨x,hx,hx'⟩ := ha
    obtain ⟨y,hy,hy'⟩ := hb
    exact ⟨x+y,by rw [map_add,hx,hy,map_add],by rw [map_add];exact (H.B.atN _).add_mem hx' hy'⟩
  mul := by
    intro n m a b ha hb
    obtain ⟨x,hx,hx'⟩ := ha
    obtain ⟨y,hy,hy'⟩ := hb
    exact ⟨x*y,by rw [map_mul,hx,hy,map_mul],by rw [map_mul,Nat.add_mul];exact H.B.mul hx' hy'⟩

theorem lift_words {m : ℕ} {x : R} (h : x ∈ L.G.W m) :
    ∃ a : A, M.red a = algebraMap R S x ∧ M.emb a ∈ H.B.atN (m*(2*r+3)) := by
  have hz : L.z ∈ (M.lifted H).W 1 := by
    refine ⟨M.coord,M.rz,?_⟩
    rw [M.ez]
    exact H.B.mono (by omega : 1 ≤ 1*(2*r+3)) H.z1
  have hj (i) : L.g i ∈ (M.lifted H).W i := by
    refine ⟨M.jet i,M.ra i,?_⟩
    rw [M.ea]
    exact H.jet i
  exact h (M.lifted H) hz hj

variable [Algebra (ZMod 2) K] [Algebra (ZMod 2) R] [Algebra (ZMod 2) S]
    [IsScalarTower (ZMod 2) K R] [IsScalarTower (ZMod 2) R S]

def cost (r : ℕ) : ℕ := 22500*(2*r+3)+1
abbrev Block (n : ℕ) := Fin (D n) × Fin (Fintype.card (Tower.Grid n))

theorem block_card (n : ℕ) : Fintype.card (Block n) = 4*D n^4 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Tower.grid_card]
  ring

/-- One extra independent index is the power of the partition function
    itself. Lift the entire grid at once into the same bounded grade. -/
theorem block (M : Bridge L J A S) (H : Equation J r) (n : ℕ) :
    ∃ x : Block n → E, LinearIndependent ℚ x ∧
      ∀ i, x i ∈ H.B.atN (cost r*D n) := by
  classical
  obtain ⟨v,hv,hw⟩ := L.lower binary T.powers_free n
  let e := (Fintype.equivFin (Tower.Grid n)).symm
  choose b hb he using fun j => M.lift_words H (hw (e j))
  let x : Block n → A := fun i => b i.2 * M.unit^i.1.val
  have hp : LinearIndependent R (fun i : Fin (D n) => (M.red M.unit)^i.val) :=
    M.free.comp Fin.val Fin.val_injective
  have hlin : LinearIndependent (ZMod 2) (fun i => M.red (x i)) := by
    simpa only [x,Function.comp_apply,map_mul,map_pow,hb] using
      grid_independent (hv.comp e e.injective) hp
  refine ⟨_,integral_lift M.emb M.inj M.red x hlin,?_⟩
  intro i
  change M.emb (b i.2 * M.unit^i.1.val) ∈ _
  rw [map_mul,map_pow,M.eG]
  apply H.B.mono _ (H.B.mul (he i.2) (powers H.g1 i.1.val))
  calc
    _ ≤ (22500*D n)*(2*r+3) + 1*D n :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 1 i.1.isLt.le) _
    _ = _ := by unfold cost; ring

#print axioms lift_words
#print axioms block_card
#print axioms block
end Bridge
end
end Joint207
