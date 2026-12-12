import Channel154Attach
open Tile148 Pauli149 Mirror150 Channel154 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154

abbrev Bit := Config Unit
def minus : Bit := fun _ => true
def r (t : ℝ) := (1+t)/2
def s (t : ℝ) := (1-t)/2

theorem diff (t : ℝ) : r t*r t-s t*s t=t := by unfold r s; ring
theorem spos {t : ℝ} (lt : t<1) : 0<s t := by unfold s; linarith

def asBool : Bool ≃ Bit where
  toFun i := fun _ => i
  invFun x := x ()
  left_inv _ := rfl
  right_inv x := by funext i; cases i; rfl

theorem casesBit (a : Bit) : a=plus ∨ a=minus := by
  have e := asBool.right_inv a
  change asBool (a ())=a at e
  cases p : a () <;> rw [p] at e
  · exact Or.inl e.symm
  · exact Or.inr e.symm

theorem bits (f : Bit → ℝ) : (∑ i,f i)=f plus+f minus := by
  rw [←Equiv.sum_comp asBool f,Fintype.sum_bool]
  exact add_comm _ _

theorem entries (t : ℝ) :
    V t (plus : Bit) plus=r t ∧ V t (plus : Bit) minus=s t ∧
    V t minus plus=s t ∧ V t minus minus=r t := by
  simp [V,edge,spin,plus,minus,r,s,sub_eq_add_neg]

variable {J : Type*} [Fintype J] [DecidableEq J]

def sub (b : Bit×J → ℝ) (a : Bit) (j : J) := b (a,j)
def stack (u v : J → ℝ) (p : Bit × J) := if p.1 () then v p.2 else u p.2

theorem first (u v : J → ℝ) : sub (stack u v) plus=u := rfl
theorem last (u v : J → ℝ) : sub (stack u v) minus=v := rfl

theorem action (t : ℝ) (A : Bit → Sq J) (b : Bit×J → ℝ) (a : Bit) :
    sub (transfer (V t) A *ᵥ b) a =
      V t a plus • (A plus *ᵥ sub b plus)+V t a minus • (A minus *ᵥ sub b minus) := by
  funext i
  simp only [sub,Matrix.mulVec,Matrix.dotProduct,Fintype.sum_prod_type,transfer,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  rw [bits]

theorem run (t : ℝ) (A : Bit → Sq J) (b : Bit×J → ℝ) (n : ℕ) (a : Bit) :
    observed (transfer (V t) A) a b (n+1) =
      V t a plus • (A plus *ᵥ observed (transfer (V t) A) plus b n) +
      V t a minus • (A minus *ᵥ observed (transfer (V t) A) minus b n) := by
  unfold observed
  rw [pow_succ',←Matrix.mulVec_mulVec]
  exact action _ _ _ _

theorem eliminate (t x y : ℝ) :
    s t*(s t*x+r t*y)=r t*(r t*x+s t*y)-t*x := by unfold s r; ring

theorem track (t : ℝ) (A : Bit → Sq J) (b : Bit×J → ℝ) (n : ℕ) :
    s t • observed (transfer (V t) A) minus b (n+1) =
      r t • observed (transfer (V t) A) plus b (n+1) -
      t • (A plus *ᵥ observed (transfer (V t) A) plus b n) := by
  obtain ⟨e,f,g,h⟩ := entries t
  rw [run,run t A b n plus,e,f,g,h]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  exact eliminate _ _ _

/-- Every initial column. The ordered product is B A. -/
theorem second (t : ℝ) (A : Bit → Sq J) (b : Bit×J → ℝ) (n : ℕ) :
    observed (transfer (V t) A) plus b (n+2) =
      r t • ((A plus+A minus) *ᵥ observed (transfer (V t) A) plus b (n+1)) -
      t • ((A minus*A plus) *ᵥ observed (transfer (V t) A) plus b n) := by
  obtain ⟨e,f,_⟩ := entries t
  rw [run t A b (n+1) plus,e,f,←Matrix.mulVec_smul,←Matrix.mulVec_smul,track,
    Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    Matrix.add_mulVec,smul_add,add_sub_assoc]

#print axioms action
#print axioms track
#print axioms second
end Single154
