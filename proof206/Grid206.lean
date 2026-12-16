import Trace206
import Mathlib.Algebra.Module.BigOperators

namespace Cubic206
open Finset
open scoped BigOperators
noncomputable section
variable {F K R : Type} [Field F] [Field K] [Field R]
    [Algebra F K] [Algebra K R] [Algebra F R] [IsScalarTower F K R]
    {d r : ℕ}

theorem grid_independent {a : Fin r → K} {v : Fin d → R}
    (ha : LinearIndependent F a) (hv : LinearIndependent K v) :
    LinearIndependent F (fun i : Fin d × Fin r => algebraMap K R (a i.2) * v i.1) := by
  rw [Fintype.linearIndependent_iff] at ha hv ⊢
  intro g h p
  rw [Fintype.sum_prod_type] at h
  let c (i : Fin d) := ∑ j, g (i,j) • a j
  have hc : ∑ i, c i • v i = 0 := by
    simp only [c,Finset.sum_smul,smul_assoc]
    simpa only [Algebra.smul_def (R := K) (A := R)] using h
  exact ha _ (hv c hc p.1) p.2

theorem square_add (two : ∀ x : R, x+x=0) (a b : R) :
    (a+b)^2 = a^2+b^2 := by
  calc
    _ = a^2 + b^2 + (a*b+a*b) := by ring
    _ = _ := by rw [two,add_zero]

theorem four_add (two : ∀ x : R, x+x=0) (a b : R) :
    (a+b)^4 = a^4+b^4 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,square_add two,square_add two,pow_mul,pow_mul]

theorem frob_independent {ι : Type} [Fintype ι] {v : ι → R}
    (hv : LinearIndependent F v) (two : ∀ x : R, x+x=0)
    (bin : ∀ c : F, c=0 ∨ c=1) {a : R} (ha : a ≠ 0) :
    LinearIndependent F (fun i => a * (v i)^4) := by
  let L : R →ₗ[F] R := {
    toFun := fun x => a*x^4
    map_add' := fun x y => by simp only [four_add two,mul_add]
    map_smul' := fun c x => by rcases bin c with rfl|rfl <;> simp }
  have hk : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change a*x^4 = 0 at hx
    by_contra hn
    exact mul_ne_zero ha (pow_ne_zero _ hn) hx
  exact hv.map' L hk

namespace Tower
variable (T : Tower K R)

abbrev Grid (n : ℕ) := Fin (D n) × Fin (4*D n^2)

theorem grid_card (n : ℕ) : Fintype.card (Grid n) = 4*D n^3 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  ring

def vertex (n : ℕ) (i : Grid n) : R := T.y ^ i.2.val * T.S i.1.val

theorem grid_free (ht : LinearIndependent F (fun j : ℕ => T.t^j)) (n : ℕ) :
    LinearIndependent F (T.vertex n) := by
  have hl := grid_independent
    (ht.comp (fun i : Fin (4*D n^2) => i.val) (fun _ _ h => Fin.ext h)) (T.ind n)
  simpa only [vertex,y,Function.comp_apply,map_pow] using hl

theorem grid_mem (C : Cost R) (h : T.Fits C) (n : ℕ) (i : Grid n) :
    T.vertex n i ∈ C.W (1875*D n) := by
  have ha := (T.P n).A.pow_mem (T.yA n) i.2.val
  have hb := T.reg n i.1.val i.1.isLt
  refine T.window C h n _ ((T.P n).A.mul_mem ha hb) ?_
  refine ((T.P n).mul_cap ha hb).trans ?_
  rw [(T.P n).power (T.yA n) T.y0,T.yp]
  have le := Nat.mul_le_mul_right (D n) (Nat.le_of_lt i.2.isLt)
  nlinarith [T.small n i.1.val i.1.isLt]

#print axioms grid_independent
#print axioms frob_independent
#print axioms grid_free
#print axioms grid_mem
#print axioms grid_card
end Tower
end
end Cubic206
