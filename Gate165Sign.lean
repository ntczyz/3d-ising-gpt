import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Gate165
variable {I : Type} [Fintype I] [LinearOrder I]
abbrev State (I : Type) := I → Bool
abbrev Tensor (I : Type) := State I → ℝ

def spin (x : Bool) : ℝ := if x then -1 else 1
theorem spin_sq (x : Bool) : spin x ^ 2=1 := by cases x <;> norm_num [spin]

def turn (i : I) (x : State I) : State I := fun j => if j=i then !(x j) else x j
def jump (a b : I) (x : State I) := turn a (turn b x)
def sign (s : Finset I) (x : State I) := ∏ j ∈ s,spin (x j)
def pre (i : I) : Finset I := univ.filter (fun j => j<i)
def mid (a b : I) : Finset I := univ.filter (fun j => a<j ∧ j<b)
def line (a b : I) : Finset I := univ.filter (fun j => a≤j ∧ j≤b)
def arc (a b : I) (closed : Bool) := if closed then line a b else mid a b
def mark (a b : I) (c : Bool) := sign (arc a b c)
def phase (i : I) (x y : State I) := sign (pre i) x * sign (pre i) y
def rel (x y : Bool) : ℝ := if x=y then 1 else -1

theorem commute (i j : I) (x : State I) : turn i (turn j x)=turn j (turn i x) := by
  funext k
  unfold turn
  split_ifs <;> rfl

theorem undo (i : I) (x : State I) : turn i (turn i x)=x := by
  funext k
  by_cases h : k=i <;> simp [turn,h]

theorem pass (i a b : I) (x : State I) : jump a b (turn i x)=turn i (jump a b x) := by
  rw [jump,commute b i,commute a i];rfl

theorem jump_a (a b : I) (x : State I) : jump a b (turn a x)=turn b x := by
  rw [pass,jump,undo]

theorem jump_b (a b : I) (x : State I) : jump a b (turn b x)=turn a x := by
  rw [jump,undo]

theorem sign_sq (s : Finset I) (x : State I) : sign s x * sign s x=1 := by
  rw [←sq,sign,←prod_pow]
  simp [spin_sq]

theorem sign_turn (s : Finset I) (x : State I) (i : I) :
    sign s (turn i x)=if i∈s then -sign s x else sign s x := by
  by_cases m : i∈s
  · rw [if_pos m,sign,sign,←mul_prod_erase _ _ m,
      ←mul_prod_erase _ (fun j => spin (x j)) m]
    have u : (∏ j ∈ s.erase i,spin (turn i x j))=∏ j ∈ s.erase i,spin (x j) :=
      prod_congr rfl (fun j h => by simp [turn,(mem_erase.mp h).1])
    have z : spin (turn i x i) = -spin (x i) := by cases h : x i <;> simp [turn,h,spin]
    rw [u,z,neg_mul]
  · rw [if_neg m]
    exact prod_congr rfl (fun j h => by simp [turn,show j≠i from fun t => m (t ▸ h)])

theorem pre_jump (a b i : I) (x : State I) :
    sign (pre i) (jump a b x) =
    if a<i then (if b<i then sign (pre i) x else -sign (pre i) x)
    else (if b<i then -sign (pre i) x else sign (pre i) x) := by
  by_cases l : a<i <;> by_cases r : b<i <;> simp [jump,sign_turn,pre,l,r]

theorem transport {a b : I} (h : a<b) (c : Bool) (x : State I) :
    sign (pre b) x = sign (pre a) x * spin (x (if c then b else a)) * mark a b c x := by
  have z : pre b=pre a ∪ insert a (mid a b) := by
    ext i; simp [pre,mid];constructor
    · intro u; rcases lt_trichotomy i a with l|l|l <;> tauto
    · intro w
      rcases lt_trichotomy i a with l|l|l
      · exact l.trans h
      · exact l ▸ h
      · have m : ¬ i<a := fun q => l.not_le q.le
        have e := l.ne'
        tauto
  have d : Disjoint (pre a) (insert a (mid a b)) := by
    rw [disjoint_left]; intro i g j
    simp [pre,mid] at g j
    rcases j with rfl|⟨j,_⟩
    · exact lt_irrefl _ g
    · exact g.not_le j.le
  have w : line a b=insert b (insert a (mid a b)) := by
    ext i; simp [line,mid]
    constructor
    · rintro ⟨l,r⟩
      rcases r.eq_or_lt with r|r
      · exact Or.inl r
      rcases l.eq_or_lt with l|l
      · exact .inr (.inl l.symm)
      · exact .inr (.inr ⟨l,r⟩)
    · rintro (rfl|rfl|⟨l,r⟩)
      · exact ⟨h.le,le_rfl⟩
      · exact ⟨le_rfl,h.le⟩
      · exact ⟨l.le,r.le⟩
  have m : a ∉ mid a b := by simp [mid]
  have n : b ∉ insert a (mid a b) := by simp [mid,h.ne']
  rw [z,sign,prod_union d]
  cases c
  · rw [prod_insert m];simp [mark,arc,sign,mul_assoc]
  · simp only [mark,arc,if_true,sign,w,prod_insert n]
    rw [mul_assoc,←mul_assoc (spin (x b)),←sq,spin_sq,one_mul]

#print axioms sign_turn
#print axioms transport
end Gate165
