import MovingPole148
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BoundaryJet148
open Finset PowerSeries MovingPole148
open scoped BigOperators
noncomputable section
abbrev Series := PowerSeries ℝ
abbrev DataSeq := ℕ → ℝ

-- Sample on the negative side x=−1/(k+1) of the singular endpoint.
def x (k : ℕ) : ℝ := -1 / ((k:ℝ)+1)
def Bdd (f : DataSeq) := ∃ C : ℝ, ∀ k, |f k| ≤ C

theorem plusB {f g : DataSeq} (a : Bdd f) (b : Bdd g) :
    Bdd (fun k => f k + g k) := by
  obtain ⟨A,h⟩ := a
  obtain ⟨B,j⟩ := b
  exact ⟨A+B,fun k => (abs_add _ _).trans (add_le_add (h k) (j k))⟩

theorem prodB {f g : DataSeq} (a : Bdd f) (b : Bdd g) :
    Bdd (fun k => f k * g k) := by
  obtain ⟨A,h⟩ := a
  obtain ⟨B,j⟩ := b
  refine ⟨A*B, fun k => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h k) (j k) (abs_nonneg _) ((abs_nonneg _).trans (h k))

theorem sumB (f : ℕ → DataSeq) (h : ∀ i, Bdd (f i)) (n : ℕ) :
    Bdd (fun k => ∑ i ∈ range n, f i k) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    simp_rw [sum_range_succ]
    exact plusB ih (h n)

-- This asks for an exact division by x at every order and a bounded
-- quotient. The series need not converge in any open disc.
def Jet (f : DataSeq) (a : Series) :=
  ∃ F : ℕ → DataSeq, F 0 = f ∧ (∀ n, Bdd (F n)) ∧
    ∀ n k, F n k = coeff ℝ n a + x k * F (n+1) k

theorem plus {f g : DataSeq} {a b : Series} (ha : Jet f a) (hb : Jet g b) :
    Jet (fun k => f k + g k) (a+b) := by
  obtain ⟨F,rfl,hf,h⟩ := ha
  obtain ⟨G,rfl,hg,j⟩ := hb
  refine ⟨fun n k => F n k + G n k,rfl,fun n => plusB (hf n) (hg n),?_⟩
  intro n k
  dsimp only
  rw [map_add,h n k,j n k]
  ring

theorem times {f g : DataSeq} {a b : Series} (ha : Jet f a) (hb : Jet g b) :
    Jet (fun k => f k * g k) (a*b) := by
  obtain ⟨F,rfl,hf,h⟩ := ha
  obtain ⟨G,rfl,hg,j⟩ := hb
  let A := fun n => coeff ℝ n a
  let B := fun n => coeff ℝ n b
  let P := fun n k => ∑ i ∈ range n, A i * G (n-i) k
  refine ⟨fun n k => P n k + F n k * G 0 k, ?_, ?_, ?_⟩
  · simp [P]
  · intro n
    exact plusB (sumB (fun i k => A i * G (n-i) k)
      (fun i => prodB ⟨|A i|,fun _ => le_rfl⟩ (hg _)) n) (prodB (hf n) (hg 0))
  intro n k
  have hp : P n k =
      (∑ i ∈ range n, A i * B (n-i)) + x k *
        (∑ i ∈ range n, A i * G (n+1-i) k) := by
    dsimp only [P]
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [j (n-i) k,show n+1-i=n-i+1 by omega]
    dsimp only [B]
    ring
  have hp' : P (n+1) k = (∑ i ∈ range n, A i * G (n+1-i) k) + A n * G 1 k := by
    dsimp only [P]
    rw [sum_range_succ,show n+1-n=1 by omega]
  have hc : coeff ℝ n (a*b) = (∑ i ∈ range n, A i*B (n-i)) + A n * B 0 := by
    rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,Nat.sub_self]
  dsimp only
  rw [hp,hp',hc,h n k,j 0 k]
  dsimp only [A,B]
  ring

theorem no_constant {f : DataSeq} {a : ℝ} (hb : Bdd f)
    (h : ∀ k, 0 = a + x k * f k) : a=0 := by
  obtain ⟨C,hC⟩ := hb
  by_contra ne
  have pos := abs_pos.mpr ne
  obtain ⟨k,hk⟩ := exists_nat_gt (C / |a|)
  have gt := (div_lt_iff pos).mp hk
  have kp : (0:ℝ)<(k:ℝ)+1 := by positivity
  have e := h k
  unfold x at e
  field_simp at e
  have eq : f k = (k+1:ℝ)*a := by linarith
  have b := hC k
  rw [eq,abs_mul,abs_of_pos kp] at b
  nlinarith

theorem vanish {f : DataSeq} {a : Series} (ha : Jet f a) (hf : ∀ k, f k=0) : a=0 := by
  obtain ⟨F,rfl,hb,h⟩ := ha
  have step (n : ℕ) (hz : ∀ k, F n k = 0) :
      coeff ℝ n a = 0 ∧ ∀ k, F (n+1) k = 0 := by
    have hz' := no_constant (a:=coeff ℝ n a) (hb (n+1)) (fun k => (hz k).symm.trans (h n k))
    refine ⟨hz',fun k => ?_⟩
    have eq := h n k
    rw [hz k,hz',zero_add] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (by unfold x; exact div_ne_zero (by norm_num) (by positivity))
  have allZ (n : ℕ) : ∀ k, F n k = 0 := by
    induction n with
    | zero => exact hf
    | succ n ih => exact (step n ih).2
  ext n
  rw [map_zero]
  exact (step n (allZ n)).1

variable {I : Type*}

def value (c : Series → DataSeq) (g : I → DataSeq) : Expr Series I → DataSeq
  | .con a => c a
  | .var i => g i
  | .add p q => fun k => value c g p k + value c g q k
  | .mul p q => fun k => value c g p k * value c g q k

def coeffOK (c : Series → DataSeq) : Expr Series I → Prop
  | .con a => Jet (c a) a
  | .var _ => True
  | .add p q => coeffOK c p ∧ coeffOK c q
  | .mul p q => coeffOK c p ∧ coeffOK c q

theorem substitute (c : Series → DataSeq) (g : I → DataSeq) (f : I → Series)
    (hj : ∀ i, Jet (g i) (f i)) (p : Expr Series I) (hc : coeffOK c p) :
    Jet (value c g p) (ev f p) := by
  induction p with
  | con => exact hc
  | var i => exact hj i
  | add p q l r => exact plus (l hc.1) (r hc.2)
  | mul p q l r => exact times (l hc.1) (r hc.2)

theorem formal_relation (c : Series → DataSeq) (g : I → DataSeq) (f : I → Series)
    (hj : ∀ i, Jet (g i) (f i)) (p : Expr Series I) (hc : coeffOK c p)
    (h : ∀ k, value c g p k=0) : ev f p = 0 :=
  vanish (substitute c g f hj p hc) h

#print axioms times
#print axioms vanish
#print axioms formal_relation
end
end BoundaryJet148
