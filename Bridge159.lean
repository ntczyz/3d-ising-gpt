import Corner156
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156
open scoped BigOperators Matrix
noncomputable section
namespace Bridge159
variable {X : Type*} [DecidableEq X] {n : ℕ}

def trigger (R : X → X) (m : ℕ) (B : Finset (Fin n)) (x : Line X n) (k : Fin n) : Prop :=
  k∈B ∧ m≤k.val ∧ R (x k)≠x k ∧
    ∀ j : Fin n,j.val<k.val → k.val≤j.val+m → R (x j)=x j

def active (R : X → X) (m : ℕ) (B : Finset (Fin n)) (x : Line X n) (i : Fin n) : Prop :=
  ∃ k : Fin n,k.val≤i.val ∧ trigger R m B x k

open Classical in
def move (R : X → X) (m : ℕ) (B : Finset (Fin n)) (x : Line X n) : Line X n :=
  fun i => if active R m B x i then R (x i) else x i

variable {R : X → X} {m : ℕ}
open Classical

theorem same_mask (inv : Function.Involutive R) (B : Finset (Fin n))
    (x : Line X n) (i : Fin n) :
    R (move R m B x i)=move R m B x i ↔ R (x i)=x i := by
  unfold move
  split
  · rw [inv]
    exact eq_comm
  · rfl

theorem unchanged (inv : Function.Involutive R) (B C : Finset (Fin n))
    (x : Line X n) (i : Fin n) :
    active R m C (move R m B x) i ↔ active R m C x i := by
  simp only [active,trigger,ne_eq,same_mask inv]

theorem involutive (inv : Function.Involutive R) (m : ℕ) (B : Finset (Fin n)) :
    Function.Involutive (move R m B) := by
  intro x
  funext i
  rw [move,if_congr (unchanged inv B B x i) rfl rfl,move]
  split <;> simp [inv _]

theorem commute (inv : Function.Involutive R) (B C : Finset (Fin n)) (x : Line X n) :
    move R m B (move R m C x)=move R m C (move R m B x) := by
  funext i
  conv_lhs => rw [move]
  conv_rhs => rw [move]
  rw [if_congr (unchanged inv C B x i) rfl rfl,
    if_congr (unchanged inv B C x i) rfl rfl]
  unfold move
  split <;> split <;> rfl

theorem moved (R : X → X) (m : ℕ) (B : Finset (Fin n)) (x : Line X n) :
    move R m B x ≠ x ↔ ∃ k, trigger R m B x k := by
  constructor
  · intro e
    by_contra h
    apply e
    funext i
    rw [move,if_neg]
    rintro ⟨k,_,q⟩
    exact h ⟨k,q⟩
  · rintro ⟨k,h⟩ eq
    have hk := congrFun eq k
    rw [move,if_pos (show active R m B x k from ⟨k,le_refl _,h⟩)] at hk
    exact h.2.2.1 hk

theorem prior (hm : 0<m) (c : X) (B : Finset (Fin n)) (x : Line X n) (i : Fin n) :
    before c (move R m B x) i =
      if active R m B x i then R (before c x i) else before c x i := by
  by_cases h : i.val=0
  · have off : ¬active R m B x i := by
      rintro ⟨k,hk,_,q,_⟩
      omega
    simp [before,h,off]
  let j : Fin n := ⟨i.val-1,by omega⟩
  have hj : j.val+1=i.val := by dsimp [j]; omega
  rw [before,dif_neg h,before,dif_neg h]
  change move R m B x j = if active R m B x i then R (x j) else x j
  rw [move]
  by_cases p : active R m B x j
  · have q : active R m B x i := by
      obtain ⟨k,hk,r⟩ := p
      exact ⟨k,by omega,r⟩
    rw [if_pos p,if_pos q]
  rw [if_neg p]
  split
  · rename_i q
    obtain ⟨k,hk,r⟩ := q
    have z : ¬ k.val≤j.val := fun le => p ⟨k,le,r⟩
    exact (r.2.2.2 j (by omega) (by omega)).symm
  · rfl

theorem wire_move (hm : 0<m) (D : X → ℝ) (V : X → X → ℝ)
    (hd : ∀ a, D (R a)=D a) (hv : ∀ a b,V (R a) (R b)=V a b)
    (c : X) (B : Finset (Fin n)) (x : Line X n) :
    wire D V c (move R m B x) = wire D V c x := by
  apply prod_congr rfl
  intro i _
  rw [prior hm,move]
  split <;> simp [hd,hv]

#print axioms involutive
#print axioms commute
#print axioms moved
#print axioms wire_move
end Bridge159
