import Corner155Gram
open Finset Mirror150 Words155 Bridge155
open scoped Matrix BigOperators
noncomputable section
namespace Corner155
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Y]

def blocks (A : Sq X) (w : Y → X → ℝ) : Sq (X × Y) :=
  fun p q => if p.2=q.2 then w p.2 q.1 * A p.1 q.1 else 0

theorem blocks_inj {A : Sq X} (f : inject A) {w : Y → X → ℝ}
    (hw : ∀ i x,0<w i x) : inject (blocks A w) := by
  intro v e
  have t (i : Y) : (fun x => v (x,i)) = 0 := by
    apply f
    funext a
    have h := congrFun e (a,i)
    simp only [back_apply,blocks,Fintype.sum_prod_type,ite_mul,zero_mul,sum_ite_eq',
      mem_univ,ite_true,mul_assoc,←mul_sum,Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (hw _ _).ne'
  exact funext (fun p => congrFun (t p.2) p.1)

theorem blocks_entry (A : Sq X) (w : Y → X → ℝ) (H : Sq (X × Y)) (p q : X × Y) :
    congrue (blocks A w) H p q =
    ∑ x,∑ y,(w p.2 x*A p.1 x) * H (x,p.2) (y,q.2) * (w q.2 y*A q.1 y) := by
  rw [congrue,mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [blocks,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.transpose_apply,ite_mul,
    mul_ite,zero_mul,mul_zero,sum_ite_eq,mem_univ,ite_true]
  simp only [mul_sum,mul_assoc]

theorem push {A : Sq X} (f : inject A) {w : Y → X → ℝ}
    (hw : ∀ i x,0<w i x) {H : Sq (X × Y)} (p : SPD H) :
    SPD (fun u v : X × Y =>
      ∑ x,∑ y,(w u.2 x*A u.1 x) * H (x,u.2) (y,v.2) * (w v.2 y*A v.1 y)) := by
  have a := congruence p (blocks_inj f hw)
  convert a using 1
  ext i j
  exact (blocks_entry A w H i j).symm

def move (X Y : Type*) (n : ℕ) :
    (Line X n × (X × Y)) ≃ (Line X (n+1) × Y) where
  toFun p := (Fin.cons p.2.1 p.1,p.2.2)
  invFun p := (Fin.tail p.1,p.1 0,p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem beam_inj {V : Sq X} (sym : ∀ i j,V i j=V j i) {n : ℕ}
    [DecidableEq X] (h : Full (beam V (n:=n))) : inject (beam V (n:=n)) := by
  intro v e
  apply funext
  apply h v
  intro x
  have a := congrFun e x
  rw [back_apply,Pi.zero_apply] at a
  refine Eq.trans (sum_congr rfl (fun y _ => ?_)) a
  exact congrArg (· * v y) (prod_congr rfl (fun i _ => sym (x i) (y i)))

#print axioms blocks_inj
#print axioms blocks_entry
#print axioms push
#print axioms beam_inj
end Corner155
