import Corner160Cube
open Finset Tile148 Classical
open scoped BigOperators
noncomputable section
namespace Fold160
variable {n : ℕ}

def adjust (p : ArrayC (n+1)) (S : Finset (Key n)) : ArrayC n :=
  fun e =>
    let z := update (lower p false) (lower p true) S e
    match e.2 with
    | none => mul z (mul (seam p false e.1) (seam p true e.1))
    | some _ => z

theorem adjusted (p : ArrayC (n+1)) (S : Finset (Key n)) (a : Config (Node n)) :
    factor read (adjust p S) a =
      factor read (update (lower p false) (lower p true) S) a *
        ∏ v, val (mul (seam p false v) (seam p true v)) (spin (a v)) := by
  rw [factor,factor,Fintype.prod_prod_type,Fintype.prod_prod_type,←prod_mul_distrib]
  refine prod_congr rfl (fun v _ => ?_)
  rw [Fintype.prod_option,Fintype.prod_option]
  simp only [adjust,read,val_mul _ _ (Pauli149.spin_sq _)]
  ring

def rows (n : ℕ) : Config (Node (n+1)) ≃ Config (Node n) × Config (Node n) where
  toFun x := (row x false,row x true)
  invFun q z := if z 0 then q.2 (Fin.tail z) else q.1 (Fin.tail z)
  left_inv x := by
    funext z
    obtain ⟨⟨b,v⟩,rfl⟩ := (Bridge155.split Bool n).surjective z
    cases b <;> simp [row,Bridge155.split]
  right_inv q := by
    apply Prod.ext <;> funext v <;> simp [row]

theorem together (p : ArrayC (n+1)) (x a : Config (Node n)) :
    factor read p ((rows n).symm (x,Tile148.flip x a)) =
      ∑ S : Finset (Key n), mono read S x * factor read (adjust p S) a := by
  have h := (rows n).apply_symm_apply (x,Tile148.flip x a)
  have l : row ((rows n).symm (x,Tile148.flip x a)) false=x := congrArg Prod.fst h
  have r : row ((rows n).symm (x,Tile148.flip x a)) true=Tile148.flip x a := congrArg Prod.snd h
  have spinProd (v : Node n) :
      spin (x v)*spin (Tile148.flip x a v) = spin (a v) := by
    rw [Corner160.mix_spin,←mul_assoc,←sq,Pauli149.spin_sq,one_mul]
  rw [full,l,r,grow read read_lin read_sq,sum_mul]
  simp only [spinProd,adjusted,mul_assoc]

#print axioms adjusted
#print axioms together
end Fold160
