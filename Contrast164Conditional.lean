import Contrast164
open Finset Tile148 Real Classical
open scoped BigOperators
noncomputable section
namespace Contrast164
variable {V E D : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]

open Fold160 in
theorem branchwise {n : ℕ} (p : ArrayC (n+1)) (a : Config (Node n)) :
    (∑ x, factor read p ((rows n).symm (x,Tile148.flip x a))) =
    (2:ℝ)^Fintype.card (Node n) *
      ∑ S : Finset (Key n), if even read S then factor read (adjust p S) a else 0 := by
  simp only [together]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl (fun S _ => ?_)
  rw [←sum_mul,orthogonal read read_lin]
  split <;> simp

def bond (K : ℝ) (x : Config V) (e : V × V) :=
  exp (K*(spin (x e.1)*spin (x e.2)))

def common (K : ℝ) (a : Config V) (e : V × V) :=
  if a e.1=a e.2 then cosh (2*K) else 1

def edgeFactor (K : ℝ) (a x : Config V) (e : V × V) :=
  link (same (tanh (2*K)) (a e.1) (a e.2)) (x e.1) (x e.2)

theorem twin (K : ℝ) (a x : Config V) (e : V × V) :
    bond K x e * bond K (Tile148.flip x a) e = common K a e * edgeFactor K a x e := by
  simp only [bond,Corner160.mix_spin,common,edgeFactor,doubled]

theorem seam (K : ℝ) (a x : Config V) (v : V) :
    exp (K*(spin (x v)*spin (Tile148.flip x a v))) = exp (K*spin (a v)) := by
  rw [Corner160.mix_spin,←mul_assoc (spin (x v)),←sq,Pauli149.spin_sq,one_mul]

def paired (K : ℝ) (A : E → V × V) (B : D → V) (a : Config V) :=
  ∑ x : Config V,
    (∏ e, bond K x (A e)) * (∏ e, bond K (Tile148.flip x a) (A e)) *
    ∏ d, exp (K*(spin (x (B d))*spin (Tile148.flip x a (B d))))

def prefactor (K : ℝ) (A : E → V × V) (B : D → V) (a : Config V) :=
  (∏ d, exp (K*spin (a (B d)))) * ∏ e, common K a (A e)

theorem positive (K : ℝ) (A : E → V × V) (B : D → V) (a : Config V) :
    0 < prefactor K A B a := by
  apply mul_pos (prod_pos (fun _ _ => exp_pos _))
  apply prod_pos
  intro e _
  rw [common]
  split
  · exact cosh_pos _
  · exact one_pos

theorem normalized (K : ℝ) (A : E → V × V) (B : D → V) (a : Config V) :
    paired K A B a = prefactor K A B a * ∑ x, ∏ e, edgeFactor K a x (A e) := by
  rw [paired,prefactor,mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [←prod_mul_distrib]
  simp only [seam,twin,prod_mul_distrib]
  ring

#print axioms branchwise
#print axioms twin
#print axioms seam
#print axioms positive
#print axioms normalized
end Contrast164
