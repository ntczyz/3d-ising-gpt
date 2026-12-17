import Reflect226
import Tilt226
set_option autoImplicit false
namespace Infra226
open Finset Real Field223
noncomputable section
variable {I V B : Type} [Fintype V] [Fintype I] [Fintype B]

def sew (f g : I→ℝ) (A B : V→I→ℝ) (k : V→ℝ) :=
  ∑i,∑j, f i*g j*exp (∑s,-k s/2*(A s i-B s j)^2)

theorem pairedHalves (f g : I→ℝ) (A B : V→I→ℝ) (k : V→ℝ) (p : ∀i,0≤k i) :
    2*sew f g A B k≤sew f f A A k+sew g g B B k := by
  let X := fun s (i : Bool×I)=>if i.1 then A s i.2 else B s i.2
  let l := fun i : Bool×I=>if i.1 then f i.2 else 0
  let r := fun i : Bool×I=>if i.1 then 0 else g i.2
  have h := plane univ X k p l r
  simpa only [sew,pair,X,l,r,Fintype.sum_prod_type,Fintype.sum_bool,if_true,
    Bool.false_eq_true,if_false,zero_mul,mul_zero,sum_const_zero,add_zero,zero_add] using h

def joinSpin (e : Bool×B≃V) : ((B→Bool)×(B→Bool))≃(V→Bool) where
  toFun z i := if (e.symm i).1 then z.1 (e.symm i).2 else z.2 (e.symm i).2
  invFun s := (fun i=>s (e (true,i)),fun i=>s (e (false,i)))
  left_inv z := by simp
  right_inv s := by
    funext i
    obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective i
    cases b <;> simp

theorem breakSides (e : Bool×B≃V) (f : V→ℝ) :
    ∑i,f i=(∑i,f (e (true,i)))+∑i,f (e (false,i)) := by
  rw [←Equiv.sum_comp e f,Fintype.sum_prod_type,Fintype.sum_bool]

variable [DecidableEq V] [DecidableEq B]

def sideWeight (U : (V→ℝ)→ℝ) (a : ℝ) (z : V→ℝ) (s : V→Bool) :=
  exp (U (fun i=>spin s i-z i)+a*∑i,(z i*spin s i-z i^2/2))
def indexedSum (U : (V→ℝ)→ℝ) (a : ℝ) (z : V→ℝ) :=
  ∑s : V→Bool,sideWeight U a z s

def half (e : Bool×B≃V) (z : V→ℝ) (b : Bool) : B→ℝ := fun i=>z (e (b,i))
def traceSide (z : B→ℝ) (i : B) (s : B→Bool) := spin s i-z i

theorem decompose (e : Bool×B≃V) (U : (V→ℝ)→ℝ) (H : (B→ℝ)→ℝ) (k : B→ℝ)
    (h : ∀z,U z=H (half e z true)+H (half e z false)+
      ∑i,-k i/2*(half e z true i-half e z false i)^2)
    (a : ℝ) (z : V→ℝ) :
    indexedSum U a z =
      sew (sideWeight H a (half e z true)) (sideWeight H a (half e z false))
        (traceSide (half e z true)) (traceSide (half e z false)) k := by
  rw [indexedSum,←Equiv.sum_comp (joinSpin e),Fintype.sum_prod_type,sew]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  unfold sideWeight
  rw [←exp_add,←exp_add,h,breakSides e (fun i=>z i*spin (joinSpin e (s,t)) i-z i^2/2)]
  unfold half
  simp only [traceSide,spin,joinSpin,Equiv.coe_fn_mk,Equiv.symm_apply_apply,
    if_true,Bool.false_eq_true,if_false]
  congr 1
  ring

#print axioms pairedHalves
#print axioms breakSides
#print axioms decompose
end
end Infra226
