import Words155Form
import Bridge155Core
open Finset Mirror150 Words155 Bridge155
open scoped Matrix BigOperators
noncomputable section
namespace Corner155
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem full {H : Sq Y} (p : SPD H) : Full H := by
  intro v e i
  have h : H *ᵥ v=0 := funext e
  by_cases a : v=0
  · rw [a]; rfl
  · have k := p.2 v a
    simp [form,h] at k

theorem congruence {H B : Sq Y} (p : SPD H) (a : inject B) : SPD (congrue B H) := by
  constructor
  · rw [congrue,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,p.1,mul_assoc]
  · intro v e
    rw [form_back]
    exact p.2 _ (fun n => e (a v n))

theorem weighted [Nonempty X] {H : X → Sq Y} {a : X → ℝ}
    (p : ∀ i,SPD (H i)) (h : ∀ i,0<a i) : SPD (∑ i,a i • H i) := by
  constructor
  · rw [Matrix.transpose_sum]
    exact sum_congr rfl (fun i _ => by rw [Matrix.transpose_smul,(p i).1])
  · intro v e
    rw [form_sum]
    exact sum_pos (fun i _ => by rw [form_scale]; exact mul_pos (h i) ((p i).2 _ e)) univ_nonempty

theorem schur [Nonempty X] [DecidableEq Y] {H : Sq Y} {V : Sq X} (p : SPD H)
    (f : Y → X) (G : Sq X) (pos : ∀ i j,0<G i j)
    (g : ∀ i j,V i j=∑ k,G i k*G j k) : SPD (fun i j => V (f i) (f j)*H i j) := by
  let B : X → Sq Y := fun k => Matrix.diagonal (fun i => G (f i) k)
  have a (k : X) : inject (B k) := by
    intro v h
    funext i
    have b := congrFun h i
    simp [back_apply,B,Matrix.diagonal_apply,ite_mul] at b
    exact b.resolve_left (pos _ _).ne'
  have q : (fun i j => V (f i) (f j)*H i j : Sq Y) =
      ∑ k : X,(1:ℝ) • congrue (B k) H := by
    ext i j
    simp only [g,Matrix.sum_apply,one_smul,congrue,B,Matrix.diagonal_transpose,
      Matrix.mul_diagonal,Matrix.diagonal_mul,sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [q]
  exact weighted (fun i => congruence p (a i)) (fun _ => zero_lt_one)

theorem reindex {H : Sq Y} (p : SPD H) (e : Z ≃ Y) :
    SPD (fun i j => H (e i) (e j)) := by
  constructor
  · ext i j
    exact congrArg (fun A : Sq Y => A (e i) (e j)) p.1
  · intro v nz
    have q : (fun i => v (e.symm i)) ≠ (0 : Y → ℝ) := by
      intro h
      exact nz (funext (fun i => by simpa using congrFun h (e i)))
    have a := p.2 _ q
    simp only [form,Matrix.mulVec,Matrix.dotProduct] at a ⊢
    simpa only [←Equiv.sum_comp e,e.symm_apply_apply] using a

#print axioms full
#print axioms congruence
#print axioms weighted
#print axioms schur
#print axioms reindex
end Corner155
