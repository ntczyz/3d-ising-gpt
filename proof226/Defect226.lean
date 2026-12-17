import Plane226
set_option autoImplicit false
namespace Infra226
open Finset
noncomputable section
variable {V B : Type} [Fintype V] [Fintype B] [DecidableEq B]

def IsReflective (J : V→V→ℝ) (B : Type) : Prop :=
  ∀i j,0<J i j → i≠j → ∃ (e : Bool×B≃V) (b : Bool) (a : B),
    cutOK J e ∧ i=e (b,a) ∧ j=e (!b,a)
def jump (w : ℝ) (x y : ℝ) : ℕ := if 0<w ∧ x≠y then 1 else 0
def defects (J : V→V→ℝ) (z : V→ℝ) := ∑i,∑j,jump (J i j) (z i) (z j)
def crossJump (J : V→V→ℝ) (e : Bool×B≃V) (z : V→ℝ) :=
  ∑i,(jump (J (e (true,i)) (e (false,i))) (z (e (true,i))) (z (e (false,i)))+
    jump (J (e (false,i)) (e (true,i))) (z (e (false,i))) (z (e (true,i))))

theorem equalEnds (J : V→V→ℝ) (z : V→ℝ) :
    defects J z=0 ↔ ∀i j,0<J i j → z i=z j := by
  constructor
  · intro h i j u
    by_contra v
    have p : jump (J i j) (z i) (z j)≤defects J z := by
      apply le_trans (b:=∑k,jump (J i k) (z i) (z k))
      · exact single_le_sum (f:=fun k=>jump (J i k) (z i) (z k))
          (fun _ _=>Nat.zero_le _) (mem_univ j)
      · exact single_le_sum (f:=fun i=>∑k,jump (J i k) (z i) (z k))
          (fun _ _=>Nat.zero_le _) (mem_univ i)
    rw [jump,if_pos ⟨u,v⟩,h] at p
    omega
  · intro h
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    exact if_neg (fun y=>y.2 (h i j y.1))

theorem jumpFormula (J : V→V→ℝ) (e : Bool×B≃V) (h : cutOK J e) (z : V→ℝ) :
    defects J z=defects (inside J e) (half e z true)+
      defects (inside J e) (half e z false)+crossJump J e z := by
  let f := fun i j=>jump (J i j) (z i) (z j)
  have g (b : Bool) (i j : B) (p : i≠j) : f (e (b,i)) (e (!b,j))=0 := by
    dsimp only [f,jump]
    rw [h.2 b i j p,if_neg (fun a=>lt_irrefl _ a.1)]
  change (∑i,∑j,f i j)=_
  rw [splitGeneral e f g]
  simp only [f,inside,half,defects,crossJump,←h.1]

theorem jumpMirror (J : V→V→ℝ) (e : Bool×B≃V) (h : cutOK J e) (z : V→ℝ) (b : Bool) :
    defects J (mirror e b z)=2*defects (inside J e) (half e z b) := by
  have u (i : Bool) : half e (mirror e b z) i=half e z b := by
    funext j
    simp only [half,mirror,Equiv.symm_apply_apply]
  have v : crossJump J e (mirror e b z)=0 := by
    simp [crossJump,jump,mirror]
  rw [jumpFormula J e h,u,u,v,add_zero,two_mul]

theorem realPanels (J : V→V→ℝ) (ferro : ∀i j,0≤J i j) (geo : IsReflective J B) :
    Panels (action J) (defects J) B := by
  intro z h
  have p : ¬∀i j,0<J i j → z i=z j := fun b=>h.ne' ((equalEnds J z).mpr b)
  push_neg at p
  obtain ⟨i,j,w,f⟩ := p
  obtain ⟨e,b,g,v,rfl,rfl⟩ := geo i j w (fun e=>f (congrArg z e))
  refine ⟨e,sideAct J e,cross J e, fun _=>add_nonneg (ferro _ _) (ferro _ _),seam J e v,?_⟩
  · have y : 0<crossJump J e z := by
      unfold crossJump
      apply sum_pos'
      · intro _ _
        exact Nat.zero_le _
      · refine ⟨g,mem_univ _,?_⟩
        have w' : jump (J (e (b,g)) (e (!b,g))) (z (e (b,g))) (z (e (!b,g)))=1 := if_pos ⟨w,f⟩
        cases b <;> simp only [Bool.not_true,Bool.not_false] at w' <;> omega
    exact mirror_cost _ _ _ _ _ _ y (jumpFormula J e v z).symm
      (jumpMirror J e v z true) (jumpMirror J e v z false)

#print axioms equalEnds
#print axioms jumpFormula
#print axioms jumpMirror
#print axioms realPanels
end
end Infra226
