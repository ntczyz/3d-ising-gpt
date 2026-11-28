import BrickLT130
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum

namespace AlgebraLT130
open scoped BigOperators Matrix
def dimensions : Fin 6 → Nat × Nat := ![(11,1),(7,2),(5,3),(4,4),(3,5),(2,7)]
def input : Array Int := (Array.range 25).map fun i => BrickLT130.expected[2*i]!
def powers (j : Nat) : Array (Array Int) := Id.run do
  let mut acc := #[((Array.range 25).map fun n => if n=0 then (1:Int) else 0)]
  for r in [:j] do
    let prev := acc[r]!
    acc := acc.push ((Array.range 25).map fun n =>
      ((List.range (n+1)).map fun i => input[i]!*prev[n-i]!).sum)
  return acc
def coeffMatrix (a b : Nat) : Array (Array Int) := Id.run do
  let n := (a+1)*(b+1)
  let p := powers b
  return (Array.range n).map fun k => (Array.range n).map fun col =>
    let i:=col%(a+1)
    if i≤k then (p[col/(a+1)]!)[k-i]! else 0

-- Fraction-free Gauss-Jordan is only a generator; checked certificates below
-- independently multiply its integer output with the original matrix.
def inverseData (mat : Array (Array Int)) := Id.run do
  let n:=mat.size
  let mut m:=(Array.range n).map fun i =>
    mat[i]! ++ (Array.range n).map (fun j => if i=j then (1:Int) else 0)
  let mut den : Int := 1
  for k in [:n] do
    if (m[k]!)[k]! == 0 then
      let mut r:=k
      for i in [k:n] do
        if (m[i]!)[k]! != 0 then
          r:=i
          break
      let tmp:=m[k]!
      m:=m.set! k m[r]!
      m:=m.set! r tmp
    let pivot:=m[k]!
    for i in [:n] do
      if i != k then
        let row:=m[i]!
        m:=m.set! i ((Array.range (2*n)).map fun j =>
          (pivot[k]!*row[j]!-row[k]!*pivot[j]!)/den)
    den:=pivot[k]!
  return (den,m.map fun row => row.extract n (2*n))
def width (e : Fin 6) : Nat := ((dimensions e).1+1)*((dimensions e).2+1)
def data (e : Fin 6) := coeffMatrix (dimensions e).1 (dimensions e).2
def cert (e : Fin 6) := inverseData (data e)
def M (e : Fin 6) (i j : Fin (width e)) : Int := ((data e)[i.val]!)[j.val]!
def L (e : Fin 6) (i j : Fin (width e)) : Int := ((cert e).2[i.val]!)[j.val]!

def check (n : Nat) (mat : Array (Array Int)) (N : Int × Array (Array Int)) : Bool :=
  decide (N.1 ≠ 0 ∧ ∀ i j : Fin n, (∑ k : Fin n, (N.2[i.val]!)[k.val]!*(mat[k.val]!)[j.val]!) =
    (if i=j then N.1 else 0))
theorem check_sound (n : Nat) (mat : Array (Array Int)) (N : Int × Array (Array Int))
    (h : check n mat N = true) : N.1 ≠ 0 ∧ ∀ i j : Fin n,
    (∑ k : Fin n, (N.2[i.val]!)[k.val]!*(mat[k.val]!)[j.val]!) = (if i=j then N.1 else 0) := by
  exact of_decide_eq_true h
theorem verified : ∀ e : Fin 6, check (width e) (data e) (cert e) = true := by native_decide
theorem exact_checks (e : Fin 6) : (cert e).1≠0 ∧ ∀ i j : Fin (width e),
    (∑ k, L e i k*M e k j)=if i=j then (cert e).1 else 0 := by
  unfold M L
  exact check_sound (width e) (data e) (cert e) (verified e)

theorem no_relation {F : Type*} [Field F] [CharZero F] (e : Fin 6)
    (c : Fin (width e) → F) (h : ∀ i, ∑ j,(M e i j:F)*c j=0) (i : Fin (width e)) : c i=0 := by
  classical
  have h' (j : Fin (width e)) : ∑ k,(L e i k:F)*(M e k j:F) =
      (if i=j then ((cert e).1:F) else 0) := by
    exact_mod_cast (exact_checks e).2 i j
  have id : ∑ j,(∑ k,(L e i k:F)*(M e k j:F))*c j = 0 := by
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,h,mul_zero,Finset.sum_const_zero]
  simp only [h',ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at id
  have hd : ((cert e).1 : F) ≠ 0 := by exact_mod_cast (exact_checks e).1
  exact (mul_eq_zero.mp id).resolve_left hd
-- Cauchy multiplication of coefficient sequences. For k<=24 this depends only on
-- the first 25 coefficients of the input series, irrespective of its tail.
def coeffPower {F : Type*} [Semiring F] (f : Nat → F) : Nat → Nat → F
  | 0,k => if k=0 then 1 else 0
  | j+1,k => ∑ t ∈ Finset.range (k+1),f t * coeffPower f j (k-t)
def bank (j k : Nat) : Int := ((powers 8)[j]!)[k]!
theorem bank_start : ∀ k : Fin 25,bank 0 k = if k.val=0 then 1 else 0 := by native_decide
theorem bank_step : ∀ j : Fin 8,∀ k : Fin 25, bank (j.val+1) k =
    ∑ t ∈ Finset.range (k.val+1),input[t]!*bank j (k.val-t) := by native_decide
theorem bank_coeff {F : Type*} [Field F] [CharZero F] (f : Nat → F)
    (hf : ∀ k<25,f k=(input[k]!:F)) (j k : Nat) (hj : j≤8) (hk : k<25) :
    coeffPower f j k = (bank j k:F) := by
  induction j generalizing k with
  | zero =>
    rw [show bank 0 k = _ from bank_start ⟨k,hk⟩]
    by_cases h : k=0 <;> simp [coeffPower,h]
  | succ j ih =>
    have step := bank_step ⟨j,by omega⟩ ⟨k,hk⟩
    change bank (j+1) k = _ at step
    rw [step,coeffPower,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    rw [hf t (by omega),ih _ (by omega) (by omega),Int.cast_mul]

theorem positions : ∀ e : Fin 6,∀ i j : Fin (width e),
    i.val<25 ∧ j.val/((dimensions e).1+1)≤7 ∧ M e i j =
      (if j.val%((dimensions e).1+1)≤i.val then
       bank (j.val/((dimensions e).1+1)) (i.val-j.val%((dimensions e).1+1)) else 0) := by native_decide

def entry {F : Type*} [Field F] (f : Nat → F) (a k col : Nat) : F :=
  if col%(a+1) ≤ k then coeffPower f (col/(a+1)) (k-col%(a+1)) else 0
theorem jet_obstruction {F : Type*} [Field F] [CharZero F] (f : Nat → F)
    (hf : ∀ k<25,f k=(input[k]!:F)) (e : Fin 6) (c : Fin (width e) → F)
    (annihilates : ∀ i : Fin (width e), ∑ j : Fin (width e),entry f (dimensions e).1 i j*c j = 0)
    (i : Fin (width e)) : c i=0 := by
  apply no_relation e c _ i
  intro r
  convert annihilates r using 1
  apply Finset.sum_congr rfl
  intro j _
  have h:=positions e r j
  rw [h.2.2]
  unfold entry
  split <;> rename_i hshift
  · rw [bank_coeff f hf _ _ (by have := h.2.1; omega) (by have := h.1; omega)]
  · simp
-- All monomials of total degree <=8 in the original variables (w,Y)
-- split into an even and an odd problem supported on 2i+j<=8 in (x,Y).
def triList := (List.range 9).bind fun j => (List.range ((8-j)/2+1)).map fun i => (i,j)
def triPair (j : Fin 25) := triList.getD j.val (0,0)
theorem triangle_support :
    triList.length=25 ∧ triList.Nodup ∧ ∀ i j : Fin 9,
      ((i.val,j.val)∈triList ↔ 2*i.val+j.val≤8) := by native_decide
def triMat : Array (Array Int) := (Array.range 25).map fun k => (Array.range 25).map fun j =>
  let ij := triList.getD j (0,0)
  if ij.1≤k then bank ij.2 (k-ij.1) else 0
def triInv := inverseData triMat
theorem tri_cert : check 25 triMat triInv=true := by native_decide
theorem tri_positions : ∀ k j : Fin 25,
    (triMat[k.val]!)[j.val]! = (if (triPair j).1≤k.val then
    bank (triPair j).2 (k.val-(triPair j).1) else 0) ∧ (triPair j).2≤8 := by native_decide

theorem total_eight {F : Type*} [Field F] [CharZero F] (f : Nat → F)
    (hf : ∀ k<25,f k=(input[k]!:F)) (v : Fin 25 → F)
    (zero : ∀ i : Fin 25,∑ j : Fin 25,
      (if (triPair j).1≤i.val then coeffPower f (triPair j).2 (i.val-(triPair j).1) else 0)*v j=0)
    (i : Fin 25) : v i=0 := by
  let M' (k j : Fin 25) := (triMat[k.val]!)[j.val]!
  let L' (k j : Fin 25) := (triInv.2[k.val]!)[j.val]!
  have checks : triInv.1≠0 ∧ ∀ k j : Fin 25,∑ l,L' k l*M' l j = if k=j then triInv.1 else 0 :=
    check_sound 25 triMat triInv tri_cert
  have no (k : Fin 25) : ∑ j,(M' k j:F)*v j=0 := by
    convert zero k using 1
    apply Finset.sum_congr rfl
    intro j _
    change ((triMat[k.val]!)[j.val]!:F)*_ = _
    rw [(tri_positions k j).1]
    split
    · rw [bank_coeff f hf _ _ (tri_positions k j).2 (by have:=k.isLt; omega)]
    · simp
  have chk (j : Fin 25) : ∑ k,(L' i k:F)*(M' k j:F) =
      (if i=j then (triInv.1:F) else 0) := by exact_mod_cast checks.2 i j
  have id : ∑ j,(∑ k,(L' i k:F)*(M' k j:F))*v j=0 := by
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,no,mul_zero,Finset.sum_const_zero]
  simp only [chk,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at id
  have hd : (triInv.1:F)≠0 := by exact_mod_cast checks.1
  exact (mul_eq_zero.mp id).resolve_left hd
-- A valuation obstruction independent of the number of y-powers and of the
-- order-48 coefficient identification. Here f is the defect 1−C in w, not x.
theorem short_power {F : Type*} [Field F] (f : Nat → F)
    (h : ∀ i, i<6 → f i=0) (j n : Nat) (hn : n<6) : coeffPower f (j+1) n = 0 := by
  unfold coeffPower
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i (by have := Finset.mem_range.mp hi; omega),zero_mul]
theorem no_primitive {F : Type*} [Field F] (f : Nat → F)
    (h : ∀ i, i<6 → f i=0) (coeff : Nat → Nat → F) (b k : Nat) (hk : k<6)
    (ann : coeff k 0 + (∑ j ∈ Finset.range b, ∑ i ∈ Finset.range (k+1),
      coeff i (j+1)*coeffPower f (j+1) (k-i)) = 0) : coeff k 0=0 := by
  have e : (∑ j ∈ Finset.range b, ∑ i ∈ Finset.range (k+1),
      coeff i (j+1)*coeffPower f (j+1) (k-i)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact Finset.sum_eq_zero (fun i _ => by rw [short_power f h _ _ (by omega),mul_zero])
  simpa [e] using ann
end AlgebraLT130








