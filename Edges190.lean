import Cluster190
import Mathlib.Tactic.LinearCombination

/-! Edges may have arbitrary names, orientations, parallel copies, and
extra boundary identifications. The FK expansion is unnormalised. -/
namespace Edges190
open Cluster190 Finset
open scoped BigOperators
open Classical
noncomputable section
variable {V E : Type*} [DecidableEq E]
local notation "Ω" => V → Bool
variable (B : V → V → Prop) (e : E → V × V)

def relation (B : V → V → Prop) (e : E → V × V) (S : Finset E) (x y : V) :=
  B x y ∨ ∃ i∈S, e i=(x,y)

theorem compatible (S : Finset E) (s : Ω) :
    agrees (relation B e S) s ↔ agrees B s ∧ ∀ i∈S, s (e i).1=s (e i).2 := by
  constructor
  · intro h
    exact ⟨fun x y b => h _ _ (Or.inl b),fun i hi => h _ _ (Or.inr ⟨i,hi,rfl⟩)⟩
  · rintro ⟨h,k⟩ x y (b|⟨i,hi,r⟩)
    · exact h x y b
    · simpa only [r] using k i hi

def edge (q : ℝ) (s : Ω) (i : E) :=
  if s (e i).1=s (e i).2 then (1-q) else 0

theorem physical (q : ℝ) (s : Ω) (i : E) :
    edge e q s i+q = if s (e i).1=s (e i).2 then 1 else q := by
  unfold edge
  split <;> ring

theorem piece (q : ℝ) (s : Ω) (S : Finset E) :
    (∏ i ∈ S, edge e q s i) =
      if ∀ i∈S, s (e i).1=s (e i).2 then (1-q)^S.card else 0 := by
  split
  · rename_i h
    rw [←prod_const]
    exact prod_congr rfl (fun i hi => if_pos (h i hi))
  · rename_i h
    push_neg at h
    obtain ⟨i,hi,g⟩ := h
    exact prod_eq_zero hi (by simp only [edge,if_neg g])

variable [Fintype V]
def activity (q : ℝ) (G S : Finset E) := (1-q)^S.card * q^(G\S).card

theorem expand (q : ℝ) (G : Finset E) (F : (Ω) → ℝ) :
    (∑ s : (Ω), (if agrees B s then F s else 0) * ∏ i ∈ G, (edge e q s i + q)) =
     ∑ S ∈ G.powerset, activity q G S * value (relation B e S) F := by
  simp only [Finset.prod_add,prod_const,mul_sum,value]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro S _
  refine sum_congr rfl ?_
  intro s _
  rw [piece]
  simp only [compatible,activity]
  by_cases h : agrees B s <;> by_cases k : ∀ i∈S, s (e i).1=s (e i).2 <;>
    simp [h,k]
  ring

theorem response (q : ℝ) (G : Finset E) {F : (Ω) → ℝ} (h : character F) :
    (∑ s : (Ω), (if agrees B s then F s else 0) * ∏ i ∈ G, (edge e q s i + q)) =
     ∑ S ∈ G.powerset, if good (relation B e S) F then activity q G S *
        Cluster190.size (relation B e S) else 0 := by
  rw [expand]
  refine sum_congr rfl ?_
  intro S _
  rw [dichotomy _ h,mul_ite,mul_zero]

theorem insert_size (S : Finset E) (i : E) :
    Cluster190.size (relation B e (insert i S)) =
    matchCount (relation B e S) (e i).1 (e i).2 := by
  simp only [Cluster190.size,value,matchCount,compatible]
  refine sum_congr rfl ?_
  intro s _
  by_cases h : s (e i).1=s (e i).2 <;> simp [h,and_assoc]

theorem split_edge (S : Finset E) (i : E) :
    2*Cluster190.size (relation B e (insert i S)) =
    if joins (relation B e S) (e i).1 (e i).2
    then 2*Cluster190.size (relation B e S) else Cluster190.size (relation B e S) := by
  rw [insert_size,conditional]

def gate (t q : ℝ) (already : Prop) := if already then t+t*q else t

theorem detailed_balance (t q : ℝ) (ht : t+q+t*q=1) (S : Finset E) (i : E) :
    let z := gate t q (joins (relation B e S) (e i).1 (e i).2)
    q*Cluster190.size (relation B e S)*z =
     (1-q)*Cluster190.size (relation B e (insert i S))*(1-z) := by
  have h := split_edge B e S i
  dsimp only [gate]
  split
  · rename_i a
    rw [if_pos a] at h
    have u := show t+t*q=1-q by linarith
    rw [u]
    rw [show Cluster190.size (relation B e (insert i S)) =
      Cluster190.size (relation B e S) by linarith]
    ring
  · rename_i a
    rw [if_neg a] at h
    rw [←h]
    have z : 2*q*t=(1-q)*(1-t) := by nlinarith
    linear_combination Cluster190.size (relation B e (insert i S))*z

#print axioms compatible
#print axioms physical
#print axioms piece
#print axioms expand
#print axioms response
#print axioms insert_size
#print axioms split_edge
#print axioms detailed_balance
end
end Edges190
