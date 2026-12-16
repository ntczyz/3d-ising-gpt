import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dimension-free spin-star equation and local detailed balance.
Complement is any weight unchanged by flipping the distinguished spin.
No assumption of independence among the other spins. -/
namespace Flip190
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]
local notation "Ω" => V → Bool

def spin (b : Bool) : ℝ := if b then 1 else -1
def toggle (v : V) (σ : Ω) := Function.update σ v (!σ v)
theorem twice (v : V) : Function.Involutive (toggle v) := by
  intro σ
  simp [toggle]
def exchange (v : V) : (Ω) ≃ (Ω) := Function.Involutive.toPerm _ (twice v)

theorem changes (v : V) (σ : Ω) : spin (toggle v σ v)= -spin (σ v) := by
  simp [toggle]
  cases σ v <;> norm_num [spin]

def bond (σ : Ω) (x y : V) := spin (σ x)*spin (σ y)
theorem square (σ : Ω) (x y : V) : bond σ x y * bond σ x y=1 := by
  unfold bond
  cases σ x <;> cases σ y <;> norm_num [spin]

def star (s : Finset V) (v : V) (t : ℝ) (σ : Ω) :=
  ∏ y ∈ s, (1+t*bond σ v y)
theorem star_cancel (s : Finset V) (v : V) (t : ℝ) (σ : Ω) :
    star s v t σ * star s v (-t) σ = (1-t*t)^s.card := by
  unfold star
  rw [←prod_mul_distrib,←prod_const]
  refine prod_congr rfl ?_
  intro y _
  calc
    _ = 1-t*t*(bond σ v y*bond σ v y) := by ring
    _ = _ := by rw [square,mul_one]

def event (q : ℝ) (σ : Ω) (v y : V) := if σ v=σ y then q else 1
def weight (q : ℝ) (s : Finset V) (v : V) (σ : Ω) :=
  ∏ y ∈ s, (if σ v=σ y then 1 else q)
def rate (q : ℝ) (s : Finset V) (v : V) (σ : Ω) :=
  (∏ y ∈ s, event q σ v y)/2

theorem polynomial (q : ℝ) (s : Finset V) (v : V) (σ : Ω) :
    rate q s v σ = q^(s.filter (fun y => σ v=σ y)).card/2 := by
  unfold rate event
  rw [←prod_filter,prod_const]

theorem scale (t q : ℝ) (ht : (1+t)*q=1-t) (s : Finset V) (v : V) (σ : Ω) :
    star s v t σ=(1+t)^s.card*weight q s v σ := by
  unfold star weight
  rw [←prod_const,←prod_mul_distrib]
  refine prod_congr rfl ?_
  intro y _
  unfold bond
  cases σ v <;> cases σ y <;> norm_num [spin] <;> linarith

theorem local_balance (q : ℝ) (s : Finset V) (v : V) (σ : Ω) :
    weight q s v σ * rate q s v σ = q^s.card/2 := by
  unfold weight rate event
  rw [←mul_div_assoc,←prod_mul_distrib,←prod_const]
  congr 1
  refine prod_congr rfl ?_
  intro y _
  split <;> simp

variable [Fintype V]
def step (q : ℝ) (s : Finset V) (v : V) (f : (Ω) → ℝ) (σ : Ω) :=
  (1-rate q s v σ)*f σ + rate q s v σ*f (toggle v σ)

theorem stationary (q : ℝ) (s : Finset V) (v : V) (R f : (Ω) → ℝ)
    (rest : ∀ σ, R (toggle v σ)=R σ) :
    ∑ σ, R σ*weight q s v σ * step q s v f σ =
       ∑ σ, R σ*weight q s v σ*f σ := by
  have b : (∑ σ, R σ*(q^s.card/2)*f (toggle v σ)) =
      ∑ σ, R σ*(q^s.card/2)*f σ := by
    simpa only [exchange,Function.Involutive.toPerm,Equiv.coe_fn_mk,rest] using
      (Equiv.sum_comp (exchange v) (fun σ => R σ*(q^s.card/2)*f σ))
  have a (σ : Ω) : R σ*weight q s v σ*step q s v f σ =
      R σ*weight q s v σ*f σ-R σ*(q^s.card/2)*f σ+R σ*(q^s.card/2)*f (toggle v σ) := by
    rw [←local_balance q s v σ,step]
    ring
  simp only [a,sum_add_distrib,sum_sub_distrib,b,sub_add_cancel]

def moment (F : (Ω) → ℝ) (g : (Ω) → ℝ) := ∑ σ, F σ * g σ

theorem cancel (t : ℝ) (s : Finset V) (v : V) (R g : (Ω) → ℝ)
    (rest : ∀ σ, R (toggle v σ)=R σ)
    (odd : ∀ σ, g (toggle v σ)= -g σ) :
    moment (fun σ => R σ*star s v t σ) (fun σ => g σ*star s v (-t) σ)=0 := by
  have b : (∑ σ, R σ*g σ) = ∑ σ, R σ * (-g σ) := by
    simpa only [exchange,Function.Involutive.toPerm,Equiv.coe_fn_mk,rest,odd] using
      (Equiv.sum_comp (exchange v) (fun σ => R σ*g σ)).symm
  simp only [mul_neg,sum_neg_distrib] at b
  have z : (∑ σ, R σ*g σ)=0 := by linarith
  calc
    _ = ∑ σ, R σ*g σ*(1-t*t)^s.card := by
      refine sum_congr rfl ?_
      intro σ _
      dsimp only
      rw [←star_cancel s v t σ]
      ring
    _ = _ := by rw [←sum_mul,z,zero_mul]

def mixed (v : V) (s : Finset V) (g : (Ω) → ℝ) (σ : Ω) :=
  g σ * ∏ y ∈ s, bond σ v y

theorem expand (t : ℝ) (s : Finset V) (v : V) (F g : (Ω) → ℝ) :
    moment F (fun σ => g σ * star s v t σ) =
      ∑ B ∈ s.powerset, t^B.card * moment F (mixed v B g) := by
  have st (σ : Ω) : star s v t σ =
      ∑ B ∈ s.powerset, t^B.card * ∏ y ∈ B, bond σ v y := by
    simp only [star,add_comm (1:ℝ),Finset.prod_add,prod_const_one,mul_one,
               prod_mul_distrib,prod_const]
  simp only [moment,st,mul_sum,mixed]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro B _
  refine sum_congr rfl ?_
  intros
  ring

theorem eliminate (t : ℝ) (s : Finset V) (v : V) (R g : (Ω) → ℝ)
    (rest : ∀ σ, R (toggle v σ)=R σ)
    (odd : ∀ σ, g (toggle v σ)= -g σ) :
    let F := fun σ => R σ*star s v t σ
    moment F g = -∑ B ∈ s.powerset.erase ∅, (-t)^B.card * moment F (mixed v B g) := by
  have h := cancel t s v R g rest odd
  rw [expand, ←add_sum_erase _ _ (show (∅ : Finset V) ∈ s.powerset by simp)] at h
  dsimp only
  apply eq_neg_of_add_eq_zero_left
  simpa only [card_empty,pow_zero,one_mul,show mixed v ∅ g=g by funext σ; simp [mixed]] using h

#print axioms twice
#print axioms changes
#print axioms square
#print axioms star_cancel
#print axioms polynomial
#print axioms scale
#print axioms local_balance
#print axioms stationary
#print axioms cancel
#print axioms expand
#print axioms eliminate
end
end Flip190
