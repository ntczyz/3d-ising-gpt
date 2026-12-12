import Bridge155
import Words155
import Mathlib.LinearAlgebra.FiniteDimensional

/-! Half-strip kernels use the central spin as their first coordinate. -/
open Finset Mirror150 Bridge155
open scoped Matrix BigOperators
noncomputable section
namespace Words155
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {D : X → ℝ} {V : Sq X} {n : ℕ}
local notation "L" => Line X

def strip (D : X → ℝ) (V : Sq X) : (n : ℕ) → Sq (L n)
  | 0 => fun _ _ => 1
  | _+1 => fun a b =>
    D (b 0) * V (a 0) (b 0) * row D V (Fin.tail a) (b 0) (Fin.tail b)

def touch (D : X → ℝ) (V : Sq X) (n : ℕ) (i : X) : Sq (L n) :=
  fun x y => row D V x i y

def back {Y : Type*} [Fintype Y] (A : Sq Y) : (Y → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun v := Aᵀ *ᵥ v
  map_add' := by intro x y; exact Matrix.mulVec_add _ _ _
  map_smul' := by intro c x; exact Matrix.mulVec_smul _ _ _

theorem back_apply {Y : Type*} [Fintype Y] (A : Sq Y) (v : Y → ℝ) (x : Y) :
    back A v x = ∑ y,A y x * v y := rfl

def inject {Y : Type*} [Fintype Y] (A : Sq Y) :=
  ∀ v, back A v=0 → v=0

def pick (i : X) (n : ℕ) : (L n → ℝ) →ₗ[ℝ] (L (n+1) → ℝ) where
  toFun w := fun a => if i=a 0 then w (Fin.tail a) else 0
  map_add' := by intro a b; ext x; by_cases e : i=x 0 <;> simp [e]
  map_smul' := by intro c a; ext x; by_cases e : i=x 0 <;> simp [e]

def restrict (v : L (n+1) → ℝ) (i : X) : L n → ℝ := fun a => v (Fin.cons i a)
def slice (i : X) (v : L (n+1) → ℝ) := pick i n (restrict v i)

theorem pick_cons (i j : X) (v : L n → ℝ) (x : L n) :
    pick i n v (Fin.cons j x) = if i=j then v x else 0 := by simp [pick]

theorem slice_at (i : X) (v : L (n+1) → ℝ) (a : L (n+1)) :
    slice i v a = if i=a 0 then v a else 0 := by
  by_cases e : i=a 0
  · subst i
    simp [slice,pick,restrict]
  · simp [slice,pick,e]

theorem touch_entry (x y : L (n+1)) (i : X) :
    touch D V (n+1) i x y = V i (y 0) * strip D V (n+1) x y := by
  simp only [touch,Bridge155.row,strip]
  rw [Fin.prod_univ_succ]
  have e (k : Fin n) : before i y k.succ = before (y 0) (Fin.tail y) k := by
    simpa using before_cons i (y 0) (Fin.tail y) k
  simp only [before_zero,e,Fin.tail]
  ring

theorem touch_back (v : L (n+1) → ℝ) (i : X) (a : L (n+1)) :
    back (touch D V (n+1) i) v a = V i (a 0)*back (strip D V (n+1)) v a := by
  simp only [back_apply,touch_entry,mul_sum,mul_assoc]

theorem strip_entry (a x : L n) (j i : X) :
    strip D V (n+1) (Fin.cons j a) (Fin.cons i x) =
      D i * V j i * touch D V n i a x := by simp [strip,touch]

theorem strip_back (i : X) (v : L (n+1) → ℝ) (a : L n) :
    back (strip D V (n+1)) v (Fin.cons i a) =
      D i * back (touch D V n i) (fun x => ∑ j,V j i * v (Fin.cons j x)) a := by
  rw [back_apply,line_sum,back_apply]
  simp only [strip_entry,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun j _ => ?_))
  ring

theorem slice_pick (i j : X) (v : L n → ℝ) :
    slice i (back (strip D V (n+1)) (pick j n v)) =
      (D i * V j i) • pick i n (back (touch D V n i) v) := by
  funext a
  rw [←Fin.cons_self_tail a]
  simp only [slice_at,Fin.cons_zero,strip_back,pick_cons,mul_ite,mul_zero,sum_ite_eq,
    mem_univ,ite_true,Pi.smul_apply,smul_eq_mul]
  split
  · rename_i e
    rw [e]
    simp only [back_apply,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  · rfl

#print axioms touch_entry
#print axioms strip_back
#print axioms slice_pick
end Words155

