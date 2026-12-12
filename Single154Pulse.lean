import Single154Solve
open Tile148 Pauli149 Mirror150 Channel154 IsingPair150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154
variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "EJ" => Finset ((Unit⊕Unit⊕J)×(Unit⊕Unit⊕J))

def Equations (t : ℝ) (E : EJ) (z : ℝ) (u v : Config J → ℝ) :=
  gap (keep t E plus) z u=jump t E minus *ᵥ v ∧
  gap (keep t E minus) z v=jump t E plus *ᵥ u

theorem two_eq (t : ℝ) (E : EJ) (z : ℝ) (b : Bit × Config J → ℝ) :
    Eig (coupled t E) z b ↔ Equations t E z (sub b plus) (sub b minus) := by
  have a : sub (coupled t E *ᵥ b) plus=
      keep t E plus *ᵥ sub b plus + jump t E minus *ᵥ sub b minus := by
    funext i
    simp only [sub,Matrix.mulVec,Matrix.dotProduct,Fintype.sum_prod_type,Pi.add_apply]
    rw [bits]
    simp [coupled,plus,minus]
  have c : sub (coupled t E *ᵥ b) minus=
      keep t E minus *ᵥ sub b minus + jump t E plus *ᵥ sub b plus := by
    funext i
    simp only [sub,Matrix.mulVec,Matrix.dotProduct,Fintype.sum_prod_type,Pi.add_apply]
    rw [bits,add_comm]
    simp [coupled,plus,minus]
  change Eig _ _ _ ↔
    z • sub b plus - keep t E plus *ᵥ sub b plus=jump t E minus *ᵥ sub b minus ∧
    z • sub b minus - keep t E minus *ᵥ sub b minus=jump t E plus *ᵥ sub b plus
  rw [sub_eq_iff_eq_add',sub_eq_iff_eq_add',←a,←c]
  constructor
  · intro h
    unfold Eig at h
    rw [h]
    exact ⟨rfl,rfl⟩
  rintro ⟨p,q⟩
  funext ⟨x,i⟩
  rcases casesBit x with rfl|rfl
  · exact congrFun p.symm _
  exact congrFun q.symm _

theorem dual_equations (t : ℝ) (E : EJ) (z : ℝ) :
    Root (forward t E) z ↔
    0<z ∧ ∃ u v,(∀ i,0<u i) ∧ (∀ i,0<v i) ∧ Equations t E z u v := by
  rw [dual_root]
  constructor
  · rintro ⟨hz,b,hb,p⟩
    exact ⟨hz,sub b plus,sub b minus,fun i => hb _,fun i => hb _,(two_eq _ _ _ _).mp p⟩
  rintro ⟨hz,u,v,hu,hv,p⟩
  refine ⟨hz,stack u v,?_,(two_eq _ _ _ _).mpr p⟩
  intro i
  unfold stack
  split
  · apply hv
  apply hu

def pulse (t : ℝ) (E : EJ) (z : ℝ) (b : Bit) (x : Config J → ℝ) :=
  jump t E b *ᵥ solve (keep t E b) z x

def SafePair (t : ℝ) (E : EJ) (z : ℝ) := Safe (keep t E plus) z ∧ Safe (keep t E minus) z

def cycle (t : ℝ) (E : EJ) (z : ℝ) (x : Config J → ℝ) :=
  pulse t E z minus (pulse t E z plus x)

theorem cycle_even (t : ℝ) (E : EJ) (z : ℝ) (x : Config J → ℝ) :
    cycle t E z x ∘ invert=cycle t E z x := jump_even _ _ _ _

theorem cycle_root {t : ℝ} (ht : 0<t) (lt : t<1) (E : EJ) (z : ℝ) :
    Root (forward t E) z ↔
    0<z ∧ SafePair t E z ∧ ∃ x,(∀ i,0<x i) ∧ x ∘ invert=x ∧ cycle t E z x=x := by
  rw [dual_equations]
  have kp := keep_pos ht lt E
  have jp := jump_pos ht lt E
  constructor
  · rintro ⟨hz,u,v,hu,hv,a,b⟩
    have sa : Safe (keep t E plus) z := by
      refine ⟨u,hu,fun i => sub_pos.mp ?_⟩
      change 0<gap (keep t E plus) z u i
      rw [a]
      exact act_pos (jp _) hv _
    have sb : Safe (keep t E minus) z := by
      refine ⟨v,hv,fun i => sub_pos.mp ?_⟩
      change 0<gap (keep t E minus) z v i
      rw [b]
      exact act_pos (jp _) hu _
    refine ⟨hz,⟨sa,sb⟩,jump t E minus *ᵥ v,act_pos (jp _) hv,jump_even _ _ _ _,?_⟩
    have p := sa.left (kp _) u
    have q := sb.left (kp _) v
    rw [a] at p
    rw [b] at q
    unfold cycle pulse
    rw [p,q]
  rintro ⟨hz,⟨sa,sb⟩,x,hx,_,e⟩
  let u := solve (keep t E plus) z x
  let y := jump t E plus *ᵥ u
  let v := solve (keep t E minus) z y
  have a : ∀ i,0<u i := sa.positive (kp _) hz hx
  have b : ∀ i,0<v i := sb.positive (kp _) hz (act_pos (jp _) a)
  exact ⟨hz,u,v,a,b,(sa.right (kp _) x).trans e.symm,sb.right (kp _) y⟩

#print axioms dual_equations
#print axioms cycle_even
#print axioms cycle_root
end Single154
