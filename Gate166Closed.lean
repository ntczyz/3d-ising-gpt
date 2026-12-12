import Gate166Gluing
import Vacuum166Reduce
open Gate165 Vacuum166 Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid166

theorem sign_choice (x y : State Port) : ∃ a,chi x y = spin a := by
  have h : chi x y * chi x y=1 := sign_sq (occupied y) x
  have p : (chi x y - 1)*(chi x y + 1) = 0 := by
    rw [sub_mul,mul_add,one_mul,mul_one,h]; ring
  rcases mul_eq_zero.mp p with u|u
  · exact ⟨false,sub_eq_zero.mp u⟩
  · exact ⟨true,eq_neg_of_add_eq_zero_left u⟩

theorem realize (x : State Port) (h : chi x all=1) : ∃ d,ok x d := by
  obtain ⟨a,i⟩ := sign_choice x fx
  obtain ⟨b,j⟩ := sign_choice x fy
  obtain ⟨c,k⟩ := sign_choice x fz
  have e : ∃ d,fx d=a ∧ fy d=b ∧ fz d=c := by
    cases a <;> cases b <;> cases c <;> decide
  obtain ⟨d,r,s,u⟩ := e
  exact ⟨d,h,by rw [r,i],by rw [s,j],by rw [u,k]⟩

theorem local_formula (t : ℝ) {x : State Port} {d : Port} (h : ok x d) :
    16*cube t x = formula (wt d) d t x := by
  have g := compressed t x
  have f : 256*cube t x = 16*formula (wt d) d t x :=
    g.symm.trans (Vacuum166.reduce h t)
  apply mul_left_cancel₀ (show (16:ℝ) ≠ 0 by norm_num)
  rw [←mul_assoc,←f]
  norm_num

theorem local_cost (t : ℝ) {x : State Port} {d : Port} (h : ok x d) (r : Tag) :
    amplitude t x (mask r)=triple t r.1 d r.2 / 16 := by
  obtain ⟨a,b,c,e⟩ := h
  rw [amplitude,mask,a,b,c,e,rowX,rowX,rowY,rowY,rowZ,rowZ,eval_half,eval_half,eval_half,triple]
  ring

theorem vanish (t : ℝ) {x : State Port} (h : chi x all ≠ 1) :
    cube t x=0 := by
  obtain ⟨a,g⟩ := sign_choice x all
  cases a
  · exact False.elim (h g)
  · rw [local_terms]
    simp [amplitude,g,spin]

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]

def coeffs (t : ℝ) (d : B → Port) (b : B) (r : Tag) :=
  triple t r.1 (d b) r.2 / 16

theorem closed_sector (L : Layout B V) (t : ℝ) (z : State V) (d : B → Port)
    (h : ∀ b,ok (z ∘ L b) (d b)) :
    (∑ x ∈ fiber (record L) z,∏ b,cube t (x ∘ L b)) =
    kept L mask (coeffs t d) z * ((kernel (record L)).card : ℝ) := by
  have w : cost L t z=coeffs t d := funext (fun b => funext (local_cost t (h b)))
  rw [sector,w]

#print axioms realize
#print axioms local_formula
#print axioms local_cost
#print axioms vanish
#print axioms closed_sector
end Grid166
