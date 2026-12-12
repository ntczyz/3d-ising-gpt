import Bridge157
import Corner156Fold
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner157
variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ}
local notation "U" => Config I

def toggle (i : I) (x : U) : U := fun j => if i=j then !(x j) else x j

def rest (i : I) (t : ℝ) (x y : U) :=
  ∏ j ∈ univ.erase i,edge t (x j) (y j)

theorem head (i : I) (t : ℝ) (x y : U) :
    V t x y=edge t (x i) (y i)*rest i t x y :=
  (mul_prod_erase _ _ (mem_univ i)).symm

theorem switch_left (i : I) (t : ℝ) (x y : U) :
    V t (toggle i x) y=edge t (!(x i)) (y i)*rest i t x y := by
  rw [head i]
  have e : rest i t (toggle i x) y=rest i t x y := by
    apply prod_congr rfl
    intro j hj
    rw [toggle,if_neg (mem_erase.mp hj).1.symm]
  rw [e]
  simp [toggle]

theorem switch_right (i : I) (t : ℝ) (x y : U) :
    V t x (toggle i y)=edge t (x i) (!(y i))*rest i t x y := by
  rw [head i]
  have e : rest i t x (toggle i y)=rest i t x y := by
    apply prod_congr rfl
    intro j hj
    rw [toggle,if_neg (mem_erase.mp hj).1.symm]
  rw [e]
  simp [toggle]

theorem unequal (ht : 0<t) (lt : t<1) (i : I) (x y : U) :
    V t x (toggle i y) ≠ V t x y := by
  have p : 0<rest i t x y := by
    apply prod_pos
    intro j _
    cases f : x j <;> cases g : y j <;> norm_num [edge,f,g,spin] <;> linarith
  rw [switch_right,head i]
  intro e
  have f := mul_right_cancel₀ p.ne' e
  cases a : x i <;> cases b : y i <;> norm_num [edge,a,b,spin] at f <;> linarith

theorem complement (t : ℝ) (c x : U) :
    V t c x*V t (opp c) x=vPair I t := by
  have h := vertical_pair t (fun _ => true) c x
  simpa [vPair,Tile148.flip,opp] using h

theorem vis (ht : 0<t) (lt : t<1) (c x y : U) :
    V t c x*V t c y ≠ V t (opp c) x*V t (opp c) y ↔
    V t c x*V t c y ≠ vPair I t := by
  have p := (Bridge157.ready ht lt (∅ : Finset (I×I))).v
  have k : (V t c x*V t c y)*(V t (opp c) x*V t (opp c) y)=(vPair I t)^2 := by
    rw [mul_mul_mul_comm,complement,complement,sq]
  have q := mul_pos (p c x) (p c y)
  have a : 0<vPair I t := by rw [←complement t c x]; exact mul_pos (p _ _) (p _ _)
  constructor
  · intro e z
    apply e
    apply mul_left_cancel₀ q.ne'
    rw [k,z,sq]
  · intro e z
    rw [←z] at k
    apply e
    nlinarith only [q,a,k]

#print axioms switch_left
#print axioms switch_right
#print axioms unequal
#print axioms vis
end Corner157
