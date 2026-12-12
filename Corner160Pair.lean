import Corner160
import Bridge155
open Finset Tile148 Classical
open scoped BigOperators
noncomputable section
namespace Fold160
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "U" => Config I
abbrev C := ℝ × ℝ
def val (p : C) (x : ℝ) := p.1+p.2*x
def mul (p q : C) : C := (p.1*q.1+p.2*q.2,p.1*q.2+p.2*q.1)
def off (p q : C) : C := (p.1*q.1,p.2*q.2)
def live (p q : C) : C := (p.2*q.1,p.1*q.2)

theorem val_mul (p q : C) {x : ℝ} (h : x^2=1) : val (mul p q) x=val p x*val q x := by
  simp only [val,mul]
  linear_combination -p.2*q.2*h

theorem pairRule (p q : C) {x : ℝ} (y : ℝ) (h : x^2=1) :
    val p x * val q (x*y)=x*val (live p q) y + val (off p q) y := by
  simp only [val,live,off]
  linear_combination p.2*q.2*y*h

variable (f : J → Config I → ℝ)
def mono (S : Finset J) (x : U) := ∏ j ∈ S,f j x
def even (S : Finset J) := ∀ x,mono f S x=1

theorem orthogonal (lin : ∀ j x a,f j (Tile148.flip x a)=f j x*f j a) (S : Finset J) :
    (∑ x,mono f S x) = if even f S then 2^Fintype.card I else 0 := by
  split
  · rename_i e
    unfold even at e
    simp only [e,sum_const,card_univ,nsmul_eq_mul,mul_one,Config,Fintype.card_fun,
      Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  · rename_i z
    unfold even at z
    push_neg at z
    obtain ⟨a,h⟩ := z
    have p := Equiv.sum_comp (Equiv.ofBijective _ (show Function.Involutive (Tile148.flip a)
      from flip_twice a).bijective) (mono f S)
    change (∑ x,mono f S (Tile148.flip a x))=_ at p
    simp only [mono,lin,prod_mul_distrib,←mul_sum] at p
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr h)
    rw [sub_mul,one_mul,sub_eq_zero]
    exact p

def factor (p : J → C) (x : U) := ∏ j,val (p j) (f j x)
def update (p q : J → C) (S : Finset J) (j : J) :=
  if j∈S then live (p j) (q j) else off (p j) (q j)

theorem grow (lin : ∀ j x a,f j (Tile148.flip x a)=f j x*f j a)
    (sq : ∀ j x,f j x^2=1) (p q : J → C) (x a : U) :
    factor f p x * factor f q (Tile148.flip x a) =
      ∑ S : Finset J,mono f S x*factor f (update p q S) a := by
  rw [factor,factor,←prod_mul_distrib]
  simp only [lin,pairRule _ _ _ (sq _ _)]
  rw [prod_add,powerset_univ]
  refine sum_congr rfl (fun S _ => ?_)
  rw [prod_mul_distrib,mono,factor,mul_assoc]
  congr 1
  rw [←prod_sdiff (subset_univ S) (f:=fun j => val (update p q S j) (f j a)),mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact prod_congr rfl (fun i hi => by rw [update,if_neg (mem_sdiff.mp hi).2])
  · exact prod_congr rfl (fun i hi => by rw [update,if_pos hi])

#print axioms val_mul
#print axioms pairRule
#print axioms orthogonal
#print axioms grow
end Fold160
