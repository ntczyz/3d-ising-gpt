import Mirror149
open scoped BigOperators Matrix
namespace Mirror149
open Finset Tile148 Diagonal148 Pauli149
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Kernel (I : Type*) := Matrix (Label I) (Label I) ℝ
def Z (x : Label I) : Mat I := word x.1 x.2

def hNext (x : Label I) (A : Finset (I × I)) : Label I :=
    (fire x.1 A.toList,x.2)
def vNext (x : Label I) (B : Finset I) : Label I :=
    (x.1,turn x.2 B)

def hKernel (q : ℝ) (E : Finset (I × I)) : Kernel I :=
  Matrix.of fun x y => ∑ A ∈ (equalEdges E x.2).powerset,
    if hNext x A=y then hwt q (equalEdges E x.2) A else 0

def vKernel (t : ℝ) : Kernel I :=
  Matrix.of fun x y => ∑ B ∈ (free x.1).powerset,
    if vNext x B=y then vwt t x.1 B else 0

def acts (A B : Mat I) (K : Kernel I) :=
    ∀ x, A * Z x * B = ∑ y, K x y • Z y

theorem hActs (q : ℝ) (hq : 0<q) (E : Finset (I × I)) :
    acts (H q E) (H q E) (hKernel q E) := by
  intro x
  rw [Z,h_expand q hq]
  simp only [hKernel,Matrix.of_apply,sum_smul]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro A _
  simp [ite_smul,Z,hNext]

theorem vActs (t : ℝ) : acts (V (I:=I) t) (V t) (vKernel t) := by
  intro x
  rw [Z,mul_assoc,v_expand]
  simp only [vKernel,Matrix.of_apply,sum_smul]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro B _
  simp [ite_smul,Z,vNext]

theorem compose {A B C D : Mat I} {P Q : Kernel I} (outer : acts A B P)
    (inner : acts C D Q) : acts (A*C) (D*B) (Q*P) := by
  intro x
  rw [← mul_assoc, mul_assoc A, mul_assoc A,inner]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,outer _,
    smul_sum,smul_smul]
  conv_rhs =>
    simp only [Matrix.mul_apply,sum_smul]
    rw [sum_comm]
  
theorem trivial_acts : acts (1 : Mat I) 1 1 := by
  intro x
  simp [Matrix.one_apply,ite_smul]

theorem powers {A : Mat I} {P : Kernel I} (h : acts A A P) (n : ℕ) :
    acts (A^n) (A^n) (P^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact trivial_acts
  | succ n ih =>
    simpa only [←pow_succ,←pow_succ'] using compose ih h

theorem scale_acts {A B : Mat I} {P : Kernel I} (h : acts A B P) (a b : ℝ) :
    acts (a • A) (b • B) ((a*b) • P) := by
  intro x
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,h]
  simp only [smul_sum,smul_smul,Matrix.smul_apply,smul_eq_mul,mul_assoc]

def raw (t q : ℝ) (E : Finset (I × I)) : Kernel I :=
    hKernel q E * vKernel t * hKernel q E

def killH (q : ℝ) (E : Finset (I × I)) : Kernel I :=
    (q^E.card)⁻¹ • hKernel q E

def P (t q : ℝ) (E : Finset (I × I)) : Kernel I :=
    killH q E * vKernel t * killH q E

def normT (t q : ℝ) (E : Finset (I × I)) : Mat I :=
    (q^E.card)⁻¹ • T t q E

theorem physical (t q : ℝ) (hq : 0<q) (E : Finset (I × I)) :
    acts (T t q E) (T t q E) (raw t q E) := by
  simpa only [T,H,raw,mul_assoc] using compose (hActs q hq E) (compose (vActs t) (hActs q hq E))

theorem normalized (t q : ℝ) (hq : 0<q) (E : Finset (I × I)) :
    acts (normT t q E) (normT t q E) (P t q E) := by
  have h := scale_acts (physical t q hq E) (q^E.card)⁻¹ (q^E.card)⁻¹
  simpa only [normT,P,raw,killH,Matrix.smul_mul,Matrix.mul_smul,smul_smul] using h

theorem paths (t q : ℝ) (hq : 0<q) (E : Finset (I × I)) (n : ℕ) (x : Label I) :
    normT t q E ^ n * Z x * normT t q E ^ n = ∑ y, (P t q E ^ n) x y • Z y :=
  powers (normalized t q hq E) n x

#print axioms hActs
#print axioms vActs
#print axioms physical
#print axioms normalized
#print axioms paths
end
end Mirror149

