import Coarse169Link
open Gate165 Grid165 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Coarse169

variable {m n p : ℕ}
def subK (K : Couplings (Large m n p)) : Couplings (Box m n p) :=
  fun i v => K i (axisScale m n p v)

def perZ (m n p : ℕ) (K : Couplings (Cells m n p)) := coarseZ (torus m n p) K

theorem axis_eq (K : Couplings (Large m n p)) (x : State (Large m n p)) (i : Axis) :
    coarse (torus (twice m) (twice n) (twice p)) K x i =
    fine (torus m n p) (subK K) (x ∘ axisScale m n p) i := by
  rw [coarse,←Equiv.prod_comp (axisScale m n p),fine]
  exact prod_congr rfl (fun v _ => by rw [←commute_step]; rfl)

theorem refine_box (K : Couplings (Large m n p)) :
    perZ (twice m) (twice n) (twice p) K=fineZ (torus m n p) (subK K) := by
  let e : State (Large m n p) ≃ State (Box m n p) :=
    (axisScale m n p).symm.arrowCongr (Equiv.refl Bool)
  rw [perZ,coarseZ,fineZ,←Equiv.sum_comp e]
  apply sum_congr rfl
  intro x _
  have q : e x=x ∘ axisScale m n p := rfl
  simp only [xyz,q,axis_eq]

def splitK (K : Couplings (Large m n p)) (s : Finset (State (Box m n p))) (d : Bool) :=
  nextK (torus m n p) (subK K) (rep A (B (torus m n p)) s) d

theorem recursion (K : Couplings (Large m n p)) :
    perZ (twice m) (twice n) (twice p) K =
    (∑ s ∈ classes A (B (torus m n p)),
      perZ m n p (splitK K s true) * perZ m n p (splitK K s false))/2 := by
  have t := halve (torus m n p) (subK K)
  rw [size_two,Nat.cast_ofNat] at t
  rw [refine_box,eq_div_iff (by norm_num : (2:ℝ)≠0),mul_comm]
  exact t

theorem base (K : Couplings (Cells 0 0 0)) :
    perZ 0 0 0 K=2 * exp (K .x (0,0,0)+K .y (0,0,0)+K .z (0,0,0)) := by
  have unique : ∀ a : Cells 0 0 0,a=(0,0,0) := by decide
  have u : (univ : Finset (Cells 0 0 0)) = {(0,0,0)} := by
    ext a
    simp only [mem_univ,mem_singleton,true_iff]
    exact unique a
  have q (x : State (Cells 0 0 0)) (i : Axis) :
      coarse (torus 0 0 0) K x i = exp (K i (0,0,0)) := by
    rw [coarse,u,prod_singleton,weight,
      show step (torus 0 0 0) i (0,0,0)=(0,0,0) from unique _,
      ←sq,spin_sq,mul_one]
  simp only [perZ,coarseZ,xyz,q,←exp_add,sum_const,card_univ,nsmul_eq_mul]
  simp [State,Fintype.card_fun,Cells,Cell,Fintype.card_prod]

#print axioms refine_box
#print axioms recursion
#print axioms base
end Coarse169
