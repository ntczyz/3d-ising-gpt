import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

namespace ChainPort143
open scoped BigOperators
noncomputable section

structure Flip (S : Type*) where
  perm : S ≃ S
  twice : Function.Involutive perm

variable {S R : Type*} [CommRing R]

def gate (v : R) (e : Flip S) (f : S → R) (s : S) := f s + v*f (e.perm s)

def toggle {I : Type*} (mask s : I → Bool) (i : I) : Bool :=
  if mask i then !(s i) else s i

theorem toggle_twice {I : Type*} (mask : I → Bool) : Function.Involutive (toggle mask) := by
  intro s
  funext i
  cases h : mask i <;> simp [toggle,h]

def timeFlip {I : Type*} (mask : I → Bool) : Flip (I → Bool) where
  perm := ⟨toggle mask,toggle mask,toggle_twice mask,toggle_twice mask⟩
  twice := toggle_twice mask

def character {I : Type*} [Fintype I] (σ : I → R) (s : I → Bool) :=
  ∏ i, if s i then σ i else 1

theorem change_character {I : Type*} [Fintype I] (σ : I → R)
    (hs : ∀ i, σ i*σ i=1) (mask s : I → Bool) :
    character σ ((timeFlip mask).perm s)=character σ mask*character σ s := by
  simp only [character,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (if toggle mask s i then σ i else 1)=_
  cases h : mask i <;> cases g : s i <;> simp [toggle,h,g,hs]

/-- Each vertical Ising edge acts by multiplying the Walsh reconstruction
by its original spin factor, provided the character changes by c on this flip. -/
theorem reconstruct_gate [Fintype S] (v c : R) (e : Flip S) (f w : S → R)
    (hw : ∀ s, w (e.perm s)=c*w s) :
    ∑ s, gate v e f s * w s = (1+v*c)*∑ s, f s*w s := by
  have reindex : ∑ s, f (e.perm s)*w s = ∑ s, f s * w (e.perm s) := by
    have h : ∀ s, e.perm (e.perm s)=s := e.twice
    simpa only [h] using e.perm.sum_comp (fun j => f j*w (e.perm j))
  have scale : (∑ s, f s * w (e.perm s)) = c*∑ s, f s*w s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [hw]
    ring
  simp only [gate,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [reindex,scale]
  ring

def column (v : R) : List (Flip S) → (S → R) → S → R
  | [],f => f
  | e::es,f => gate v e (column v es f)

theorem column_append (v : R) (a b : List (Flip S)) (f : S → R) :
    column v (a++b) f=column v a (column v b f) := by
  induction a with
  | nil => rfl
  | cons e es ih => exact congrArg (gate v e) ih

theorem gate_inverse (v : R) (e : Flip S) (f : S → R) :
    gate (-v) e (gate v e f) = fun s => (1-v^2)*f s := by
  funext s
  simp only [gate,e.twice s]
  ring

theorem column_scale (v c : R) (es : List (Flip S)) (f : S → R) :
    column v es (fun s => c*f s) = fun s => c*column v es f s := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext s
    simp only [column,ih,gate]
    ring

/-- Valid for any list of involutive edges, even if the moves do not commute. -/
theorem column_inverse (v : R) (es : List (Flip S)) (f : S → R) :
    column (-v) es.reverse (column v es f) = fun s => (1-v^2)^es.length*f s := by
  induction es with
  | nil => simp [column]
  | cons e es ih =>
    rw [List.reverse_cons,column_append]
    change column (-v) es.reverse (gate (-v) e (gate v e (column v es f))) = _
    rw [gate_inverse,column_scale,ih]
    funext s
    simp only [List.length_cons,pow_succ]
    ring

def diagonal (d : S → R) (f : S → R) (s : S) := d s * f s

theorem column_injective [IsDomain R] (v : R) (es : List (Flip S))
    (hv : 1-v^2 ≠ 0) : Function.Injective (column v es) := by
  intro f g h
  have h' := congrArg (column (-v) es.reverse) h
  rw [column_inverse,column_inverse] at h'
  funext s
  exact mul_left_cancel₀ (pow_ne_zero _ hv) (congrFun h' s)

theorem diagonal_injective [IsDomain R] (d : S → R) (hd : ∀ s, d s ≠ 0) :
    Function.Injective (diagonal d) := by
  intro f g h
  funext s
  exact mul_left_cancel₀ (hd s) (congrFun h s)

/-- m+1 horizontal bonds, source weight of each horizontal edge included.
The endpoint vertices have no on-site factor in this kernel. -/
def chain (d : S → R) (v : R) (es : List (Flip S)) (m : ℕ) :=
  diagonal d ∘ (column v es ∘ diagonal d)^[m]

/-- The old shared endpoint becomes interior and takes exactly one vertex factor. -/
theorem glue (d : S → R) (v : R) (es : List (Flip S)) (m n : ℕ) :
    chain d v es m ∘ column v es ∘ chain d v es n=chain d v es (m+1+n) := by
  funext f
  rw [show m+1+n=m+(n+1) by omega]
  simp only [chain,Function.comp_apply]
  rw [Function.iterate_add_apply _ m (n+1), Function.iterate_succ_apply']
  rfl

theorem chain_injective [IsDomain R] (d : S → R) (v : R) (es : List (Flip S))
    (m : ℕ) (hv : 1-v^2 ≠ 0) (hd : ∀ s, d s ≠ 0) :
    Function.Injective (chain d v es m) :=
  (diagonal_injective d hd).comp
    (((column_injective v es hv).comp (diagonal_injective d hd)).iterate m)

#print axioms reconstruct_gate
#print axioms change_character
#print axioms column_inverse
#print axioms glue
#print axioms chain_injective
end
end ChainPort143
