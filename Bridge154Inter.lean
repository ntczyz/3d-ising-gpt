import Bridge154Major
import Bridge153Order
import Intertwine153
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151
open Pauli149 (Mat plus)
noncomputable section
namespace Bridge154
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => Config J
local notation "S" => Config (I ⊕ J)

def lift (h : W → ℝ) (v : U → ℝ) : Future S := fun x _ => v (x ∘ Sum.inl) * h (x ∘ Sum.inr)

def Matches (K : Step S) (A : Lang S) (h : W → ℝ) (B : Mat I) :=
  ∀ v : U → ℝ, back K A (lift h v) = lift h (Bᵀ *ᵥ v)

variable {K : Step (Config (I ⊕ J))} {A : Lang (Config (I ⊕ J))} {s : Config (I ⊕ J) → Bool}
variable {d : ℕ} {h : Config J → ℝ} {B : Mat I}

theorem lift_part (h : W → ℝ) (v : U → ℝ) (p : U → Bool) :
    part (fun x => p (x ∘ Sum.inl)) (lift h v) = lift h (gate p *ᵥ v) := by
  funext x q
  rw [part,lift,lift,Disjoint153.gate_value]
  split <;> simp

theorem lift_add (h : W → ℝ) (v r : U → ℝ) :
    lift h v + lift h r = lift h (v+r) := by
  funext x _
  simp [lift,add_mul]

theorem Matches.visit (ok : valid A s d) (m : Matches K A h B) (p : U → Bool) (R : ℕ) :
    Matches K (seek A (fun x => p (x ∘ Sum.inl)) R) h (Return150.visit B p R) := by
  induction R with
  | zero =>
    intro v
    funext x q
    simp [back,seek,Return150.visit,lift]
  | succ R ih =>
    intro v
    rw [seek_back ok,m,lift_part,
      show off (fun x : S => p (x ∘ Sum.inl)) = (fun x => off p (x ∘ Sum.inl)) from rfl,
      lift_part,ih,lift_add,Return150.step]
    simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.add_mulVec,
      ←Matrix.mulVec_mulVec,gate,Matrix.diagonal_transpose]

theorem Matches.narrow (ok : valid A s d) (m : Matches K A h B) (i : I) (R : ℕ) :
    Matches K (Words151.narrow A (pin (Sum.inl i)) R) h (Return150.cut B (pin i) R) := by
  intro v
  rw [narrow_back,show pin (Sum.inl i : I ⊕ J) = (fun x => pin i (x ∘ Sum.inl)) from rfl,
    lift_part,m.visit ok,Return150.cut,Matrix.transpose_mul,←Matrix.mulVec_mulVec]
  simp only [gate,Matrix.diagonal_transpose]

theorem Matches.run (ok : valid A s d) (m : Matches K A h B) (l : List I) (R : ℕ) :
    Matches K (Words151.run R A (l.map Sum.inl)) h (process R B l) := by
  induction l generalizing B A s d with
  | nil => exact m
  | cons i _ ih => exact ih (valid_narrow ok _ _) (m.narrow ok i R)

theorem matches_start (K : Step S) (B : Mat I) (h : W → ℝ)
    (st : ∀ i q b, (∑ a : W, K (Sum.elim b a) i q * h a) =
      B b (i ∘ Sum.inl) * h (i ∘ Sum.inr)) :
    Matches K atom h B := by
  intro v
  funext i q
  simp only [back,atom,sum_singleton,chargePath,cost,lift,Matrix.mulVec,Matrix.dotProduct,
    Matrix.transpose_apply]
  let f (b : U) (a : W) := K (Sum.elim b a) i q * (v b * h a)
  have e (x : S) : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext k
    cases k <;> rfl
  have reindex := Disjoint153.split_sum f
  simp only [f,e] at reindex
  rw [reindex,sum_mul]
  apply sum_congr rfl
  intro b _
  simp only [mul_left_comm _ (v b),←mul_sum,st]
  ring

theorem matches_end {R : ℕ} {l : List I}
    (m : Matches K atom h B) (hp : ∀ i,0≤h i) (all : ∀ i,i∈l)
    (norm : process R B l plus plus=1) :
    back K (Words151.run R atom (l.map Sum.inl))
      (lift h (fun _ => 1)) ≤ lift h (fun _ => 1) := by
  have a := m.run valid_atom l R
  rw [a]
  intro i q
  have e : ((process R B l)ᵀ *ᵥ (fun _ => 1)) (i ∘ Sum.inl) ≤ 1 := by
    have eq := eval_run valid_atom B R l
    rw [eval_atom] at eq
    rw [←eq,Matrix.mulVec,Matrix.dotProduct,sum_eq_single (plus (I:=I))]
    · rw [Matrix.transpose_apply,mul_one]
      by_cases h : i ∘ Sum.inl=plus
      · rw [h,eq,norm]
      · apply le_trans _ zero_le_one
        apply le_of_eq
        apply sum_eq_zero
        intro w hw
        have r := (valid_run valid_atom R l _ _ w hw).2.1
        exact False.elim (h (funext fun k => ((passed_iff ..).mp r).2 k (all k)))
    · intro b _ ne
      rw [Matrix.transpose_apply,mul_one]
      apply sum_eq_zero
      intro w hw
      have r := (valid_run valid_atom R l _ _ w hw).1
      exact False.elim (ne (funext fun k => ((passed_iff ..).mp r).2 k (all k)))
    · simp
  exact mul_le_mul_of_nonneg_right e (hp _)

#print axioms Matches.run
#print axioms matches_start
#print axioms matches_end
end Bridge154
