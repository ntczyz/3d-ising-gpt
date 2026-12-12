import Corner158Block
open Finset Tile148 Mirror150 Bridge155 Corner155 Flip158 Bridge158
open scoped Matrix BigOperators
noncomputable section
namespace Corner159
variable {n : ℕ}

def waitV (t : ℝ) (d : U) := if d false=d true then t else (1+t^2)/2
def swapV (t : ℝ) (d : U) := if d false=d true then 0 else (1-t^2)/2

def gate (t : ℝ) (e d : U) :=
  (if e=d then waitV t d else 0) + (if e=bar d then swapV t d else 0)

theorem free (t : ℝ) :
    ((1+t^2)/2)^2 - ((1-t^2)/2)^2=t^2 := by ring

theorem phase_gate (t : ℝ) (e d : U) (nz : gate t e d≠0) :
    phase e=phase d := by
  by_cases eq : e=d
  · rw [eq]
  by_cases b : e=bar d
  · rw [b,phase,phase,A_bar]
  exact False.elim (nz (by simp [gate,eq,b]))

set_option maxHeartbeats 1200000 in
theorem atom_step (t : ℝ) {p : ℝ} (ep : p^2=1) (d x : U) :
    (∑ y,V t x y * atom p d y) =
      waitV t d * atom p d x + swapV t d * atom p (bar d) x := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Bridge158.pair.surjective d
  obtain ⟨⟨i,j⟩,rfl⟩ := Bridge158.pair.surjective x
  rw [←Equiv.sum_comp Bridge158.pair,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h : p=1 ∨ p= -1 := by
    have f : (p-1)*(p+1)=0 := by linarith
    rcases mul_eq_zero.mp f with e|e <;> [left;right] <;> linarith
  rcases h with rfl|rfl <;> cases a <;> cases b <;> cases i <;> cases j <;>
    norm_num [V,Fintype.prod_bool,edge,spin,Bridge158.pair,atom,phase,A,waitV,swapV,bar] <;>
    ring

theorem atom_sum (t : ℝ) {p : ℝ} (ep : p^2=1) (d x : U) :
    (∑ y,V t x y * atom p d y) = ∑ e,atom p e x*gate t e d := by
  rw [atom_step t ep]
  simp only [gate,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

theorem parity_gate (t : ℝ) (u v : L n) (nz : kernel (gate t) n u v≠0) :
    Bridge158.parity u=Bridge158.parity v := by
  apply prod_congr rfl
  intro i hi
  exact phase_gate t _ _ fun z => nz (prod_eq_zero hi z)

#print axioms free
#print axioms atom_step
#print axioms atom_sum
#print axioms parity_gate
end Corner159
