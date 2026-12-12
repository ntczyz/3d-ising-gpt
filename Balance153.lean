import Mean153
open Finset Mirror150 Tile148 Return150 PrefixRoot152 Real IsingPair150 Fold151Rank Words151
open Bridge153 (order)
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace Disjoint153
variable {U : Type*}

structure FlowLaw (A : (U → U → ℝ) → ℝ) : Prop where
  unit : A (fun _ _ => 1)=1
  add : ∀ f g, A (fun i j => f i j+g i j)=A f+A g
  scale : ∀ (a : ℝ) f, A (fun i j => a*f i j)=a*A f
  pos : ∀ f, (∀ i j, 0≤f i j) → 0≤A f
  balance : ∀ g : U → ℝ, A (fun i _ => g i)=A (fun _ j => g j)

theorem charge_one (x : U) (p : List U) : charge (fun _ _ => 1) x p = p.length := by
  induction p generalizing x with
  | nil => simp [charge]
  | cons i _ ih => simp [charge,ih,add_comm]

theorem charge_add (f g : U → U → ℝ) (x : U) (p : List U) :
    charge (fun i j => f i j+g i j) x p=charge f x p+charge g x p := by
  induction p generalizing x with
  | nil => simp [charge]
  | cons i _ ih => rw [charge,charge,charge,ih]; ring

theorem charge_scale (a : ℝ) (f : U → U → ℝ) (x : U) (p : List U) :
    charge (fun i j => a*f i j) x p=a*charge f x p := by
  induction p generalizing x with
  | nil => simp [charge]
  | cons i _ ih => rw [charge,charge,ih,mul_add]

theorem charge_pos {f : U → U → ℝ} (h : ∀ i j, 0≤f i j) (x : U) (p : List U) :
    0 ≤ charge f x p := by
  induction p generalizing x with
  | nil => exact le_rfl
  | cons i _ ih => exact add_nonneg (h _ _) (ih _)

theorem charge_end (g : U → ℝ) (x y : U) (p : List U) :
    charge (fun i _ => g i) x (p++[y]) =
      charge (fun _ j => g j) x (p++[y]) + g x - g y := by
  induction p generalizing x with
  | nil => simp [charge]
  | cons i _ ih =>
    rw [List.cons_append,charge,charge,ih]
    ring

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {M : Mat I} {y : ℝ} {R : ℕ} {l : List I}
theorem flow_average (nn : Positive M) (root : IsRoot M l R y) (m : ℕ) :
    FlowLaw (average M y R l m) := by
  have pos := span_pos nn root.1 (Nat.succ_pos m) root.2
  constructor
  · have e : charge (fun _ _ => 1) (plus (I:=I))=span := funext (charge_one _)
    rw [average,e,div_self pos.ne']
  · intro f g
    simp only [average,total,charge_add,mul_add,sum_add_distrib,add_div]
  · intro a f
    simp only [average,total,charge_scale,mul_left_comm _ a,←mul_sum,mul_div_assoc]
  · intro f h
    apply div_nonneg _ pos.le
    apply sum_nonneg
    intro p _
    exact mul_nonneg (mul_nonneg (pow_pos root.1 _).le (path_pos nn _ _)) (charge_pos h _ _)
  · intro g
    unfold average total
    congr 1
    exact sum_congr rfl fun p hp => by
      obtain ⟨q,e⟩ := pack_ends _ _ _ _ hp
      rw [e,charge_end,add_sub_cancel_right]

def physical (M : Mat (I⊕J)) (y : ℝ) (R : ℕ) (l : List (I⊕J)) (m : ℕ)
    (f : Config J → Config J → ℝ) :=
  average M y R l m (readRight I f)

theorem physical_flow {M : Mat (I⊕J)} {l : List (I⊕J)}
    (nn : Positive M) (root : IsRoot M l R y) (m : ℕ) :
    FlowLaw (physical M y R l m) := by
  have k := flow_average nn root m
  exact ⟨k.unit,fun f g => k.add (readRight I f) (readRight I g),
    fun a f => k.scale a (readRight I f),fun f h => k.pos (readRight I f) (fun _ _ => h _ _),
    fun g => k.balance (fun x => g (x ∘ Sum.inr))⟩

#print axioms charge_end
#print axioms flow_average
#print axioms physical_flow
end Disjoint153
