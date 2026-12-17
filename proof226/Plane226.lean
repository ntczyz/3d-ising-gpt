import Action226
set_option autoImplicit false
namespace Infra226
open Finset Real
noncomputable section
variable {V B : Type} [Fintype V] [Fintype B] [DecidableEq B]

def cutOK (J : V→V→ℝ) (e : Bool×B≃V) :=
  (∀i j,J (e (true,i)) (e (true,j))=J (e (false,i)) (e (false,j))) ∧
  ∀b i j,i≠j → J (e (b,i)) (e (!b,j))=0

def inside (J : V→V→ℝ) (e : Bool×B≃V) (i j : B) := J (e (true,i)) (e (true,j))
def cross (J : V→V→ℝ) (e : Bool×B≃V) (i:B) :=
  J (e (true,i)) (e (false,i))+J (e (false,i)) (e (true,i))
def sideAct (J : V→V→ℝ) (e : Bool×B≃V) (x : B→ℝ) :=
  action (inside J e) x+(∑i,cross J e i)/2

theorem splitGeneral {T : Type} [AddCommMonoid T] (e : Bool×B≃V) (f : V→V→T)
    (h : ∀b i j,i≠j → f (e (b,i)) (e (!b,j))=0) :
    ∑i,∑j,f i j=(∑i,∑j,f (e (true,i)) (e (true,j)))+
      (∑i,∑j,f (e (false,i)) (e (false,j)))+
      ∑i,(f (e (true,i)) (e (false,i))+f (e (false,i)) (e (true,i))) := by
  have g (u : V→T) : ∑i,u i=(∑i,u (e (true,i)))+∑i,u (e (false,i)) := by
    rw [←Equiv.sum_comp e u,Fintype.sum_prod_type,Fintype.sum_bool]
  have y (b : Bool) (i : B) :
      (∑j,f (e (b,i)) (e (!b,j)))=f (e (b,i)) (e (!b,i)) := by
    rw [sum_eq_single i]
    · intro j _ w
      exact h b i j (Ne.symm w)
    · simp
  have l := y true
  have r := y false
  simp only [Bool.not_true,Bool.not_false] at l r
  rw [g]
  simp only [g (f _),l,r,sum_add_distrib]
  ac_rfl

theorem seam (J : V→V→ℝ) (e : Bool×B≃V) (h : cutOK J e) (z : V→ℝ) :
    action J z=sideAct J e (half e z true)+sideAct J e (half e z false)+
      ∑i,-cross J e i/2*(half e z true i-half e z false i)^2 := by
  let f := fun i j=>J i j*(1-(z i-z j)^2/2)
  have g (b : Bool) (i j : B) (p : i≠j) : f (e (b,i)) (e (!b,j))=0 := by
    dsimp only [f]
    rw [h.2 b i j p,zero_mul]
  have v : ∑i,(f (e (true,i)) (e (false,i))+f (e (false,i)) (e (true,i)))=
      (∑i,cross J e i)+∑i,-cross J e i/2*(half e z true i-half e z false i)^2 := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [f,cross,half]
    ring
  change (∑i,∑j,f i j)=_
  rw [splitGeneral e f g,v]
  simp only [f,sideAct,action,inside,half,←h.1]
  ring

#print axioms splitGeneral
#print axioms seam
end
end Infra226
