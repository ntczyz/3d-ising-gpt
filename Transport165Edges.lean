import Transport165Bound
import Mathlib.Data.Finset.Card
open Finset
open scoped BigOperators
noncomputable section
namespace Transport165
variable {E I J : Type*} [DecidableEq E] {t : ℝ}

def turn (D F : Finset E) := (F \ D) ∪ (D \ F)

theorem undo (D F : Finset E) : turn D (turn D F)=F := by
  ext e
  by_cases a : e ∈ D <;> by_cases b : e ∈ F <;> simp [turn,a,b]

theorem toggle_weight (a : 0≤t) (b : t≤1) (D F : Finset E) :
    t^D.card*t^F.card ≤ t^(turn D F).card := by
  rw [←pow_add]
  have h : turn D F ⊆ D ∪ F := by
    intro e p
    rcases mem_union.mp p with m|m
    · exact mem_union.mpr (Or.inr (mem_sdiff.mp m).1)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mp m).1)
  exact pow_le_pow_of_le_one a b ((card_le_card h).trans (card_union_le _ _))

def cross (D : Finset E) (X Y : Finset (Finset E))
    (h : ∀ F, F∈X ↔ turn D F∈Y) : X ≃ Y where
  toFun F := ⟨turn D F.val,(h _).mp F.property⟩
  invFun F := ⟨turn D F.val,(h _).mpr (by rw [undo];exact F.property)⟩
  left_inv F := Subtype.ext (undo _ _)
  right_inv F := Subtype.ext (undo _ _)

def weight (t : ℝ) (X : Finset (Finset E)) := ∑ F : X, t^F.val.card

theorem transfer (a : 0≤t) (b : t≤1) {D : Finset E} (four : D.card=4)
    (X Y : Finset (Finset E)) (h : ∀ F, F∈X ↔ turn D F∈Y) :
    t^4 * weight t X ≤ weight t Y := by
  rw [←four,weight,weight,mul_sum,←Equiv.sum_comp (cross D X Y h)]
  exact sum_le_sum (fun F _ => toggle_weight a b D F.val)

theorem cube (a : 0<t) (b : t<1) {D : Finset E} (four : D.card=4)
    (X : Finset (Finset E)) (h : ∀ F, F∈X ↔ turn D F∈X)
    (s : Finset E → Bool) (neg : ∀ F, s (turn D F) = !(s F)) :
    |∑ F : X, if s F.val then -(t^F.val.card) else t^F.val.card| ≤
      delta (t^4)*weight t X := by
  rw [←four]
  apply twisted (pow_pos a _) (cross D X X h) (fun F => t^F.val.card)
    (fun F => s F.val) (fun F => neg F.val) (fun F => toggle_weight a.le b.le D F.val)
  intro F
  have p := toggle_weight a.le b.le D (turn D F.val)
  rw [undo] at p
  exact p

theorem stack [Fintype I] [DecidableEq J] (a : 0<t) (b : t<1)
    (T : J → I ≃ I) (D : J → Finset E) (four : ∀ j, (D j).card=4)
    (X : I → Finset (Finset E)) (perm : ∀ j i F, F∈X i ↔ turn (D j) F∈X (T j i))
    (m : J → I → Bool × Bool) (self : ∀ j i, m j (T j i) = both (m j i))
    (rest : ∀ j k i, j≠k → m k (T j i) = m k i)
    (S : Finset J) (z : I → ℝ)
    (bound : ∀ i, |z i|≤discounted (t^4) (fun i => weight t (X i)) m S i) :
    |∑ i, z i| ≤ eta (t^4)^S.card * ∑ i,weight t (X i) := by
  have small : t^4<1 := by
    have u := pow_le_pow_of_le_one a.le b.le (show 1≤4 by decide)
    rw [pow_one] at u
    exact u.trans_lt b
  apply amplitude (pow_pos a _) small T _ m _ _ _ self rest S z bound
  · exact fun i => sum_nonneg (fun F _ => pow_nonneg a.le _)
  · exact fun j i => transfer a.le b.le (four j) _ _ (perm j i)
  · intro j i
    apply transfer a.le b.le (four j)
    intro F
    rw [perm j i (turn (D j) F),undo]

#print axioms toggle_weight
#print axioms transfer
#print axioms cube
#print axioms stack
end Transport165
