import Channel154Free
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Invisible vectors persist under the signed Ising transfer. -/
open Mirror150 Finset Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
variable {W : Sq X} {S : Finset X} {t : ℝ}

def Invisible (W : Sq X) (S : Finset X) (v : X → ℝ) : Prop :=
  ∀ i ∈ S, v i=0 ∧ (W *ᵥ v) i=0

def active (W : Sq X) (S : Finset X) (i : X) : Prop :=
  ∃ v, Invisible W S v ∧ v i≠0

def observe (W : Sq X) (S : Finset X) : (X → ℝ) →ₗ[ℝ] ((↥S → ℝ) × (↥S → ℝ)) where
  toFun v := (fun i => v i,fun i => (W *ᵥ v) i)
  map_add' := by intro x y; dsimp only; rw [Matrix.mulVec_add]; rfl
  map_smul' := by intro c x; dsimp only; rw [Matrix.mulVec_smul]; rfl

theorem some_active (W : Sq X) (S : Finset X) (small : 2*S.card < Fintype.card X) :
    ∃ i,active W S i := by
  have no : ¬ Function.Injective (observe W S) := by
    intro p
    have q := LinearMap.finrank_le_finrank_of_injective p
    rw [FiniteDimensional.finrank_prod,FiniteDimensional.finrank_pi,
      FiniteDimensional.finrank_pi,Fintype.card_coe] at q
    omega
  rw [Function.Injective] at no
  push_neg at no
  obtain ⟨x,y,h,k⟩ := no
  obtain ⟨i,e⟩ := Function.ne_iff.mp k
  refine ⟨i,x-y,?_,sub_ne_zero.mpr e⟩
  intro j hj
  have a : observe W S (x-y)=0 := by rw [map_sub,h,sub_self]
  exact ⟨congrFun (congrArg Prod.fst a) ⟨j,hj⟩,congrFun (congrArg Prod.snd a) ⟨j,hj⟩⟩

theorem duality (ht : 0<t) (v : Config I → ℝ) :
    V t *ᵥ (fun i => parity i*(V t *ᵥ v) i) = (t^Fintype.card I) • (fun i => parity i * v i) := by
  have k : (V (I:=I) t) * U plus * V t = (t^Fintype.card I) • U plus := by
    have p := V_intertwine (I:=I) plus t⁻¹ (inv_ne_zero ht.ne')
    rw [inv_inv] at p
    rw [p,Matrix.smul_mul,mul_assoc,V_inverse t ht.ne',mul_one]
  have op (w : Config I → ℝ) :
      U plus *ᵥ w = (fun i => parity i * w i) := by
    funext i
    have eq (j : Config I) : Tile148.flip plus j = j := by funext a; simp [Tile148.flip,plus]
    simp [U,eq,Matrix.mulVec,Matrix.dotProduct]
  have s := congrArg (fun M : Mat I => M *ᵥ v) k
  dsimp only at s
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,op] at s
  rw [s]
  funext i
  simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,smul_eq_mul,
    Pi.smul_apply,mul_assoc,←mul_sum]
  exact congrArg (fun a => t^Fintype.card I*a) (congrFun (op v) i)

def CanEscape (W : Sq X) (S : Finset X) : Prop :=
  ∀ i, active W S i → ∃ v, (∀ j, ¬active W S j → v j=0) ∧
     (∀ j∈S,(W *ᵥ v) j=0) ∧ (W *ᵥ v) i≠0

theorem escape (ht : 0<t) (S : Finset (Config I)) : CanEscape (V t) S := by
  intro i h
  obtain ⟨v,hv,vi⟩ := h
  let w := fun j => parity j * (V t *ᵥ v) j
  have p := duality ht v
  have e : Invisible (V t) S w := by
    intro j hj
    refine ⟨by dsimp only [w]; rw [(hv j hj).2,mul_zero],?_⟩
    dsimp only [w]
    rw [p,Pi.smul_apply,smul_eq_mul,(hv j hj).1,mul_zero,mul_zero]
  refine ⟨w,fun j h => by_contra (fun k => h ⟨w,e,k⟩),fun j hj => (e j hj).2,?_⟩
  dsimp only [w]
  rw [p,Pi.smul_apply,smul_eq_mul]
  have b : parity i ≠ 0 := by
    intro z
    have g := parity_sq i
    simp [z] at g
  exact mul_ne_zero (pow_ne_zero _ ht.ne') (mul_ne_zero b vi)

#print axioms some_active
#print axioms duality
#print axioms escape
end Channel154

