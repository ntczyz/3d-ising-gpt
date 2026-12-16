import Insert192
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.Finprod

/-! A finite zero-free theorem for inhomogeneous ferromagnetic Ising
weights. S denotes the set of minus spins, z their site fugacities. -/
namespace Circle192
open Asano192 Finset
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
def wire (S : Finset V) (u v : V) (w : ℂ) :=
  if (u∈S ↔ v∈S) then (1:ℂ) else w
def site (S : Finset V) (z : V → ℂ) := ∏ i ∈ S,z i
def set2 (z : V → ℂ) (u v : V) (x y : ℂ) : V → ℂ :=
  fun i => (if i=u ∨ i=v then 1 else z i)*(if i=u then x else 1)*(if i=v then y else 1)
def mute (z : V → ℂ) (u v : V) : V → ℂ := fun i => if i=u ∨ i=v then 1 else z i

theorem site2 (S : Finset V) (z : V → ℂ) (u v : V) (x y : ℂ) :
    site S (set2 z u v x y) =
     site S (mute z u v)*(if u∈S then x else 1)*(if v∈S then y else 1) := by
  simp only [site,set2,mute,prod_mul_distrib]
  simp

theorem original (z : V → ℂ) (u v : V) (h : u≠v) : set2 z u v (z u) (z v)=z := by
  funext i
  by_cases e : i=u
  · subst i; simp [set2,h]
  by_cases f : i=v
  · subst i; simp [set2,h.symm]
  simp [set2,e,f]

theorem inside2 {z : V → ℂ} (u v : V) (h : u≠v)
    (hz : ∀ i,inside (z i)) {x y : ℂ} (hx : inside x) (hy : inside y) :
    ∀ i,inside (set2 z u v x y i) := by
  intro i
  by_cases e : i=u
  · subst i; simpa [set2,h] using hx
  by_cases f : i=v
  · subst i; simpa [set2,h.symm] using hy
  simpa [set2,e,f] using hz i

variable (a b : E → V) (q : E → ℝ)
def wt (F : Finset E) (S : Finset V) :=
  ∏ i ∈ F, wire S (a i) (b i) (q i)
def Z (F : Finset E) (z : V → ℂ) :=
  ∑ S : Finset V, wt a b q F S * site S z
def part (F : Finset E) (z : V → ℂ) (u v : V) (l r : Bool) :=
  ∑ S : Finset V, if decide (u∈S)=l ∧ decide (v∈S)=r
    then wt a b q F S * site S (mute z u v) else 0

theorem sectors (F : Finset E) (z : V → ℂ) (u v : V) (x y w : ℂ) :
    (∑ S : Finset V, wire S u v w * wt a b q F S * site S (set2 z u v x y)) =
     part a b q F z u v false false + w*part a b q F z u v true false*x +
     w*part a b q F z u v false true*y + part a b q F z u v true true*x*y := by
  simp only [part,mul_sum,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [site2]
  by_cases l : u∈S <;> by_cases r : v∈S <;> simp [wire,l,r] <;> ring

theorem before (F : Finset E) (z : V → ℂ) (u v : V) (x y : ℂ) :
    Z a b q F (set2 z u v x y) =
     part a b q F z u v false false + part a b q F z u v true false*x +
     part a b q F z u v false true*y + part a b q F z u v true true*x*y := by
  simpa [wire,Z] using sectors a b q F z u v x y 1

theorem after (F : Finset E) (z : V → ℂ) (i : E) (hi : i ∉ F) (h : a i≠b i) :
    let u := a i
    let v := b i
    Z a b q (insert i F) z =
     part a b q F z u v false false + q i*part a b q F z u v true false*z u +
     q i*part a b q F z u v false true*z v + part a b q F z u v true true*z u*z v := by
  have e := sectors a b q F z (a i) (b i) (z (a i)) (z (b i)) (q i)
  rw [original z _ _ h] at e
  simpa only [Z,wt,prod_insert hi] using e

theorem empty (z : V → ℂ) : Z a b q ∅ z = ∏ i, (z i+1) := by
  rw [prod_add]
  simp [Z,wt,site]

theorem ferromagnetic (F : Finset E) (simple : ∀ i∈F, a i≠b i)
    (p : ∀ i∈F, 0≤q i) (k : ∀ i∈F,q i≤1) :
    ∀ z : V → ℂ, (∀ i, inside (z i)) → Z a b q F z ≠ 0 := by
  induction F using Finset.induction_on with
  | empty =>
    intro z hz
    rw [empty]
    apply prod_ne_zero_iff.mpr
    intro i _
    have u := small 1 1 (z i) one_ne_zero le_rfl (hz i)
    simpa [add_comm] using u
  | @insert i F hi ih =>
    intro z hz
    have sub : F ⊆ insert i F := subset_insert _ _
    have u := ih (fun e he => simple e (sub he)) (fun e he => p e (sub he))
      (fun e he => k e (sub he))
    have m := mem_insert_self i F
    have h := simple i m
    let A := part a b q F z (a i) (b i)
    have g : safe (A false false) (A true false) (A false true) (A true true) := by
      intro x y hx hy
      have t := u _ (inside2 _ _ h hz hx hy)
      rw [before] at t
      exact t
    rw [after a b q F z i hi h]
    exact Insert192.join _ _ _ _ g (q i) (p i m) (k i m) _ _ (hz _) (hz _)

#print axioms site2
#print axioms original
#print axioms inside2
#print axioms sectors
#print axioms before
#print axioms after
#print axioms empty
#print axioms ferromagnetic
end
end Circle192
