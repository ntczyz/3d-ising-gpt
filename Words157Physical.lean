import Words157Matrix
import Corner156

open Finset Matrix Tile148 Pauli149 Bridge155 Corner155 Corner156
noncomputable section
namespace Words157

def code : Fin 4 ≃ Config Bool where
  toFun := ![fun _ => false,fun i => !i,fun i => i,fun _ => true]
  invFun := fun x => if x false then (if x true then 3 else 1)
    else (if x true then 2 else 0)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    intro x
    cases a : x false <;> cases b : x true <;> funext i <;> cases i <;> simp [a,b]
    rfl

def bond : Finset (Bool×Bool) := {(false,true)}
def tau (u : ℝ) := (u-1)/(u+1)
def site (u : ℝ) : Fin 4 → ℝ := ![u,1,1,u]
def center (u : ℝ) : Fin 4 → ℝ := ![u^2,1,1,1]

theorem edge_one {u : ℝ} (p : 1<u) (i j : Bool) :
    edge (tau u) i j = (if i=j then u else 1)/(u+1) := by
  have n : u+1≠0 := by linarith
  cases i <;> cases j <;> norm_num [tau,edge,spin] <;> field_simp <;> ring

theorem plane_one {u : ℝ} (p : 1<u) (i : Fin 4) :
    plane (tau u) bond (code i)=2*site u i/(u+1) := by
  have n : u+1≠0 := by linarith
  fin_cases i <;> norm_num [plane,bond,pair,code,spin,tau,site] <;> field_simp <;> ring

theorem vertical_one {u : ℝ} (p : 1<u) (i j : Fin 4) :
    V (tau u) (code i) (code j)=vertical u i j/(u+1)^2 := by
  rw [V,Matrix.of_apply,Fintype.prod_bool,edge_one p,edge_one p,div_mul_div_comm,sq (u+1)]
  apply congrArg (· / ((u+1)*(u+1)))
  fin_cases i <;> fin_cases j <;> norm_num [vertical,code,sq]

theorem first_one {u : ℝ} (p : 1<u) (i : Fin 4) :
    plane (tau u) bond (code i) * V (tau u) (fun _ => false) (code i) =
      2*u*center u i/(u+1)^3 := by
  change plane (tau u) bond (code i) * V (tau u) (code 0) (code i)=_
  rw [vertical_one p,plane_one p]
  fin_cases i <;> norm_num [vertical,site,center] <;> field_simp <;> ring

def physicalFour (t : ℝ) : Four :=
  fun i j => dressed t bond (fun _ => false) 1 (fun _ => code i) (fun _ => code j)

theorem sum_one (t : ℝ) (i j : Fin 4) :
    physicalFour t i j = plane t bond (code i)*V t (fun _ => false) (code i) *
    ∑ k : Fin 4,plane t bond (code k)*V t (code i) (code k)*V t (code k) (code j) := by
  have s (x y : Config Bool) : V t x y=V t y x :=
    congrArg (fun M : Matrix (Config Bool) (Config Bool) ℝ => M y x) (V_symm t)
  rw [physicalFour,Corner156.dressed,square,rect_cons,line_sum]
  simp [wire,Bridge155.row,before_zero,rect_zero]
  rw [←Equiv.sum_comp code]
  left
  apply sum_congr rfl
  intro k _
  rw [s (code j)]

theorem physical_raw {u : ℝ} (p : 1<u) :
    physicalFour (tau u) = (4*u/(u+1)^8) • raw u := by
  ext i j
  rw [sum_one,first_one p,Matrix.smul_apply,smul_eq_mul,raw,Matrix.mul_apply,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [plane_one p,vertical_one p,vertical_one p,Matrix.mul_diagonal,Matrix.diagonal_mul]
  unfold site center
  field_simp
  ring

#print axioms code
#print axioms sum_one
#print axioms physical_raw
end Words157
