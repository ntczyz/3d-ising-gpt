import Channel154Failure
open Mirror150 Finset Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Channel154.Mixed
variable {X Y I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype Y]
variable {t : ℝ}

def twist (t : ℝ) (v : Config I → ℝ) : Config I → ℝ :=
  fun i => parity i * (V t *ᵥ v) i

theorem squared (ht : 0<t) (v : Config I → ℝ) :
    twist t (twist t v) = (t^Fintype.card I) • v := by
  funext i
  change parity i * (V t *ᵥ (fun j => parity j * (V t *ᵥ v) j)) i = _
  rw [duality ht,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm,←mul_assoc (parity i),parity_sq,one_mul]

def action (W : Sq X) (a : X → ℝ) : X → ℝ := fun i => ∑ j,a j * W j i

theorem action_nonzero (ht : 0<t) {a : Config I → ℝ} (ha : a≠0) :
    action (V t) a ≠ 0 := by
  intro g
  have e : V t *ᵥ a = 0 := by
    funext i
    change (∑ j,V t i j * a j) = (0 : Config I → ℝ) i
    rw [←g]
    apply sum_congr rfl
    intro j _
    have u : V t j i=V t i j := congrArg (fun M : Sq (Config I) => M i j) (V_symm t)
    rw [u,mul_comm]
  have d := squared ht a
  have k : twist t a=0 := by funext i; rw [twist,e,Pi.zero_apply,mul_zero]
  rw [k,show twist t (0 : Config I → ℝ)=0 by funext i; simp [twist]] at d
  exact ha ((smul_eq_zero.mp d.symm).resolve_left (pow_ne_zero _ ht.ne'))

def eval (P : Y → X → ℝ) (v : X → ℝ) := fun y => ∑ i,P y i * v i

def linear (t : ℝ) (P : Y → Config I → ℝ) :
    (Config I → ℝ) →ₗ[ℝ] ((Y → ℝ) × (Y → ℝ)) where
  toFun v := (eval P v,eval P (twist t v))
  map_add' := by
    intro x y
    apply Prod.ext <;> funext j <;>
      simp [eval,twist,Matrix.mulVec_add,mul_add,sum_add_distrib]
  map_smul' := by
    intro c x
    apply Prod.ext <;> funext j <;>
      simp [eval,twist,Matrix.mulVec_smul,mul_left_comm _ c,←mul_sum]

def reach (t : ℝ) (P : Y → Config I → ℝ) (i : Config I) :=
  ∃ v, linear t P v = 0 ∧ v i≠0

theorem nonempty (t : ℝ) (P : Y → Config I → ℝ)
    (small : 2*Fintype.card Y < Fintype.card (Config I)) : ∃ i,reach t P i := by
  have no : ¬ Function.Injective (linear t P) := by
    intro p
    have q := LinearMap.finrank_le_finrank_of_injective p
    rw [FiniteDimensional.finrank_prod,FiniteDimensional.finrank_pi,
      FiniteDimensional.finrank_pi] at q
    omega
  rw [Function.Injective] at no
  push_neg at no
  obtain ⟨x,y,h,k⟩ := no
  obtain ⟨i,e⟩ := Function.ne_iff.mp k
  exact ⟨i,x-y,by rw [map_sub,h,sub_self],sub_ne_zero.mpr e⟩

def Good (W : Sq X) (P : Y → X → ℝ) (J : X → Prop) :=
  ∀ i, J i → ∃ v, (∀ j, ¬J j → v j=0) ∧ eval P v=0 ∧ (W *ᵥ v) i≠0

theorem support (ht : 0<t) (P : Y → Config I → ℝ) :
    Good (V t) P (reach t P) := by
  intro i hi
  obtain ⟨v,hv,vi⟩ := hi
  let w := twist t v
  have a : eval P v=0 := congrArg Prod.fst hv
  have b : eval P w=0 := congrArg Prod.snd hv
  have k : linear t P w=0 := by
    apply Prod.ext
    · exact b
    · change eval P (twist t (twist t v))=0
      rw [squared ht]
      funext y
      have g : ∑ j,P y j*v j=0 := congrFun a y
      simp only [eval,Pi.smul_apply,smul_eq_mul,mul_left_comm _ (t^Fintype.card I),
        ←mul_sum,g,mul_zero,Pi.zero_apply]
  refine ⟨w,fun j h => by_contra (fun e => h ⟨w,k,e⟩),b,?_⟩
  change (V t *ᵥ (fun j => parity j * (V t *ᵥ v) j)) i ≠ 0
  rw [duality ht,Pi.smul_apply,smul_eq_mul]
  have d : parity i≠0 := by
    intro p
    have u := parity_sq i
    simp [p] at u
  exact mul_ne_zero (pow_ne_zero _ ht.ne') (mul_ne_zero d vi)

#print axioms squared
#print axioms action_nonzero
#print axioms nonempty
#print axioms support
end Channel154.Mixed

