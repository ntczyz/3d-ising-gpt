import Gate165Stable
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Gate165
variable {I : Type} [Fintype I] [LinearOrder I]

def nilState (I : Type) : State I := fun _ => false
def occupied (x : State I) := univ.filter (fun i => x i=true)

theorem sign_nil (s : Finset I) : sign s (nilState I)=1 := by simp [sign,nilState,spin]

theorem same_phase (i j : I) (z : State I) :
    phase j (turn i (nilState I)) (turn i z) = sign (pre j) z := by
  rw [phase,sign_turn,sign_turn,sign_nil]
  split <;> ring

theorem actual (i : I) (z : State I) (f : Tensor I) (j : I) :
    term f f (turn i (nilState I)) (turn i z) j =
      if z j=true then sign (pre j) z * f (jump j i (nilState I)) * f (jump j i z) else 0 := by
  rw [term,same_phase]
  have h : turn i (nilState I) j = turn i z j ↔ z j=false := by
    by_cases e : j=i
    · subst j;cases k : z i <;> simp [turn,nilState,k]
    · simp only [turn,if_neg e,nilState]; exact eq_comm
  simp only [h]
  cases z j <;> simp [jump]

theorem wick {f : Tensor I} (h : matchgate f) (x : State I) (i : I)
    (g : x i=true) (l : ∀ j,j<i → x j=false) :
    f (nilState I)*f x =
    -∑ j ∈ (occupied x).erase i,sign (pre j) x * f (jump j i (nilState I)) * f (jump j i x) := by
  have d := h (turn i (nilState I)) (turn i x)
  simp only [actual,←sum_filter] at d
  have e : i ∈ occupied x := mem_filter.mpr ⟨mem_univ _,g⟩
  have w : sign (pre i) x=1 :=
    prod_eq_one (fun j r => by rw [l j (mem_filter.mp r).2];rfl)
  unfold occupied at e
  rw [←add_sum_erase _ _ e,w,one_mul,jump,jump,undo,undo] at d
  exact eq_neg_of_add_eq_zero_left d

#print axioms wick
end Gate165
