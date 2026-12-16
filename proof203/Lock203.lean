import Gain198
namespace Lock203
open Ferro198 GraphSources105 Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Source (V : Type*) := V → ℕ
abbrev Test (V : Type*) := Source V → ℝ

/-- Unnormalised lock. Each requested equality contributes a factor 2. -/
def lock (w : Weight V) : List (Source V) → Weight V
  | [] => w
  | b::L => bond (lock w L) 1 b

def gsum : List (Source V) → Test V → ℝ
  | [], f => f 0
  | b::L, f => gsum L (fun q => f q+f (q+b))

theorem gsum_add (L : List (Source V)) (f g : Test V) :
    gsum L (fun q => f q+g q)=gsum L f+gsum L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons b L ih =>
    simp only [gsum]
    rw [←ih]
    congr 1
    funext q
    ring

theorem gsum_mul (L : List (Source V)) (c : ℝ) (f : Test V) :
    gsum L (fun q => c*f q)=c*gsum L f := by
  induction L generalizing f with
  | nil => rfl
  | cons b L ih =>
    simp only [gsum,←mul_add]
    exact ih _

theorem gsum_mono (L : List (Source V)) {f g : Test V} (h : ∀ a,f a≤g a) :
    gsum L f≤gsum L g := by
  induction L generalizing f g with
  | nil => exact h 0
  | cons b L ih =>
    rw [gsum,gsum]
    exact ih fun a => add_le_add (h a) (h _)

theorem gsum_nonneg (L : List (Source V)) {f : Test V} (h : ∀ a,0≤f a) :
    0≤gsum L f := by
  induction L generalizing f with
  | nil => exact h 0
  | cons b L ih =>
    rw [gsum]
    exact ih (fun q => add_nonneg (h _) (h _))

theorem average (w : Weight V) (L : List (Source V)) (p : Source V) :
    gsum L (fun q => mean w (p+q))=mom (lock w L) p / Z w := by
  induction L generalizing p with
  | nil => simp [gsum,lock,mean]
  | cons b L ih =>
    rw [lock,mstep,one_mul,add_div,←ih,←ih,gsum,gsum_add]
    simp only [add_assoc,add_comm b]

variable {w : Weight V} (hw : Ferro w)
theorem den (L : List (Source V)) :
    gsum L (mean w)= Z (lock w L)/Z w := by
  simpa only [zero_add,Z] using average w L 0

theorem den_lower (h : Ferro w) (L : List (Source V)) :
    1≤gsum L (mean w) := by
  induction L with
  | nil => exact (div_self (zpos h).ne').symm.le
  | cons b L ih =>
    rw [gsum,gsum_add]
    exact le_add_of_le_of_nonneg ih (gsum_nonneg L fun q => (interval h _).1)

theorem exact_ratio (h : Ferro w) (L : List (Source V)) (p : Source V) :
    mean (lock w L) p - mean w p = gsum L (cov w p) / gsum L (mean w) := by
  have hz := zpos h
  have hL := den_lower h L
  rw [den,le_div_iff hz,one_mul] at hL
  have hp : 0<Z (lock w L) := lt_of_lt_of_le hz hL
  have e : cov w p = (fun q => mean w (p+q)+(-mean w p)*mean w q) := by
    funext q
    rw [cov]
    ring
  rw [e,gsum_add,gsum_mul,average,den]
  unfold mean
  field_simp
  ring

theorem characteristic (w : Weight V) (L : List (Source V)) (σ : V → Bool) :
    lock w L σ=w σ*(if ∀ b ∈ L,chi b σ=1 then (2:ℝ)^L.length else 0) := by
  classical
  induction L with
  | nil => simp [lock]
  | cons b L ih =>
    rw [lock,bond,ih,List.length_cons]
    have h : chi b σ=1 ∨ chi b σ= -1 := by
      have q : (chi b σ-1)*(chi b σ- -1)=0 := by nlinarith [chi_sq b σ]
      simpa only [mul_eq_zero,sub_eq_zero] using q
    rcases h with e|e
    · simp only [List.forall_mem_cons,e,true_and,one_mul,pow_succ]
      split_ifs <;> ring
    · simp [e]

#print axioms average
#print axioms den_lower
#print axioms exact_ratio
#print axioms characteristic
end
end Lock203
