import Arc226
set_option autoImplicit false
namespace Infra226
noncomputable section
variable {V : Type}
def Connected (J : V→V→ℝ) : Prop := ∀z : V→ℝ,(∀i j,0<J i j → z i=z j) → ∃s,z=fun _=>s

variable {n : ℕ} [NeZero n]
def cycle (K : ℝ) (i j : ZMod (2*n)) :=
  (if j=i+1 then K/2 else 0) + (if i=j+1 then K/2 else 0)

theorem cycleNonneg (K : ℝ) (p : 0≤K) :
    ∀i j,0≤cycle (n:=n) K i j := by
  intro i j
  unfold cycle
  split_ifs <;> linarith

theorem cyclePlate (K : ℝ) (p : ZMod (2*n)) : cutOK (cycle K) (cycleRef p) := by
  constructor
  · intro i j
    change cycle K (arc p (true,i)) (arc p (true,j)) =
      cycle K (arc p (false,i)) (arc p (false,j))
    have l (s t : Fin n) : arc p (true,t)=arc p (true,s)+1 ↔
        arc p (false,s)=arc p (false,t)+1 := by
      simp only [arc,Bool.false_eq_true,if_false,if_true]
      constructor <;> intro h <;> linear_combination h
    rw [cycle,cycle,if_congr (l i j) rfl rfl,if_congr (l j i) rfl rfl,add_comm]
  · intro b i j h
    change cycle K (arc p (b,i)) (arc p (!b,j))=0
    cases b
    · obtain ⟨u,v⟩ := crossLeft p j i h.symm
      rw [Bool.not_false,cycle,if_neg v,if_neg u,add_zero]
    · obtain ⟨u,v⟩ := crossLeft p i j h
      rw [Bool.not_true,cycle,if_neg u,if_neg v,add_zero]

theorem cycleReflect (K : ℝ) : IsReflective (cycle (n:=n) K) (Fin n) := by
  intro i j w _
  by_cases h : j=i+1
  · refine ⟨cycleRef i,true,0,cyclePlate K i,?_,?_⟩
    · change i=arc i (true,0)
      simp [arc]
    · change j=arc i (false,0)
      simp [arc,h]
  have e : i=j+1 := by
    by_contra v
    rw [cycle,if_neg h,if_neg v,add_zero] at w
    exact lt_irrefl _ w
  refine ⟨cycleRef j,false,0,cyclePlate K j,?_,?_⟩
  · change i=arc j (false,0)
    simp [arc,e]
  · change j=arc j (true,0)
    simp [arc]

theorem cycleConn (K : ℝ) (p : 0<K) : Connected (cycle (n:=n) K) := by
  intro z h
  refine ⟨z 0,?_⟩
  have v (i : ZMod (2*n)) : z i=z (i+1) := by
    apply h
    unfold cycle
    split_ifs <;> first | contradiction | linarith
  have u (m : ℕ) : z m=z 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ,←v,ih]
  funext i
  simpa only [ZMod.natCast_zmod_val] using u i.val

#print axioms cyclePlate
#print axioms cycleReflect
#print axioms cycleConn
end
end Infra226
