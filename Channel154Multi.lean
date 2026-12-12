import Channel154Hidden
open Mirror150 Finset Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {X J I : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I]
variable {W : Sq X} {A : X → Sq J} {S : Finset X}
local notation "Coeffs" => X → List X → ℝ

def follow (W : Sq X) (S : Finset X) (b : X → ℝ) (c : Coeffs) (j k : X) :=
  b j*W j k-∑ s ∈ S,c s [j]*W s k

def tailRule (c : Coeffs) (j : X) : Coeffs := fun s => shift (c s) j

def multi (W : Sq X) (S : Finset X) :
    (n : ℕ) → (X → ℝ) → (Coeffs) → (Fin (n+1) → X) → ℝ
  | 0, b, _, w => b (w 0)
  | n+1, b, c, w =>
    multi W S n (follow W S b c (w 0)) (tailRule c (w 0)) (Fin.tail w)

theorem choose_next (ok : CanEscape W S) (b : X → ℝ) (c : Coeffs) (j : X)
    (hj : active W S j) (bj : b j≠0) :
    ∃ k, active W S k ∧ follow W S b c j k≠0 := by
  obtain ⟨v,hv,hs,h⟩ := ok j hj
  have eq : (∑ k,follow W S b c j k * v k) = b j * (W *ᵥ v) j := by
    simp only [follow,sub_mul,sum_sub_distrib,sum_mul,mul_assoc,←mul_sum]
    have e : (∑ k,∑ s ∈ S,c s [j]*(W s k*v k)) = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro s es
      rw [←mul_sum]
      exact mul_eq_zero_of_right _ (hs s es)
    rw [e,sub_zero]
    rfl
  by_contra! p
  apply mul_ne_zero bj h
  rw [←eq]
  apply sum_eq_zero
  intro k _
  by_cases u : active W S k
  · rw [p k u,zero_mul]
  · rw [hv k u,mul_zero]

theorem survives (ok : CanEscape W S) (n : ℕ) (b : X → ℝ) (c : Coeffs) (j : X)
    (hj : active W S j) (bj : b j≠0) :
    ∃ w, multi W S n b c w≠0 := by
  induction n generalizing b c j with
  | zero => exact ⟨fun _ => j,bj⟩
  | succ n ih =>
    obtain ⟨k,hk,bk⟩ := choose_next ok b c j hj bj
    obtain ⟨w,e⟩ := ih _ (tailRule c j) k hk bk
    exact ⟨Fin.cons j w,by simpa only [multi,Fin.cons_zero,Fin.tail_cons] using e⟩

def delayed (W : Sq X) (A : X → Sq J) (B : X → Sq J) (i : X) :=
  walk W A B 1 i

theorem one_later (W : Sq X) (A : X → Sq J) (B : X → Sq J) (n : ℕ) (i : X) :
    walk W A (delayed W A B) n i = walk W A B (n+1) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [walk]
    simp only [ih]
    rfl

def train (W : Sq X) (A : X → Sq J) (B : X → Sq J) (n : ℕ) (b : X → ℝ) :=
  ∑ i, b i • (A i * walk W A B n i)

def defect (W : Sq X) (A : X → Sq J) (S : Finset X) (n : ℕ) (b : X → ℝ) (c : Coeffs) :=
  train W A (fun _ => 1) n b -
    ∑ s ∈ S, trial W A s (c s) (delayed W A (fun _ => 1)) n

theorem train_follow (W : Sq X) (A : X → Sq J) (S : Finset X) (B : X → Sq J)
    (n : ℕ) (b : X → ℝ) (c : Coeffs) (j : X) :
    train W A B n (follow W S b c j) =
      b j • walk W A B (n+1) j - ∑ s ∈ S,c s [j] • walk W A B (n+1) s := by
  simp only [train,follow,walk,sub_smul,Finset.sum_smul,Finset.smul_sum,smul_smul,
    sum_sub_distrib]
  congr 1
  rw [sum_comm]

theorem defect_step (W : Sq X) (A : X → Sq J) (S : Finset X)
    (n : ℕ) (b : X → ℝ) (c : Coeffs) :
    defect W A S (n+1) b c =
      ∑ j,A j * defect W A S n (follow W S b c j) (tailRule c j) := by
  rw [defect,train]
  simp only [trial_step,one_later]
  rw [sum_comm (s:=S),←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [defect,train_follow,←Finset.mul_sum,sum_add_distrib,←Matrix.mul_smul,←mul_sub,
    sub_add_eq_sub_sub]
  rfl

theorem expanded_multi (W : Sq X) (A : X → Sq J) (S : Finset X)
    (n : ℕ) (b : X → ℝ) (c : Coeffs) :
    defect W A S n b c = ∑ w,multi W S n b c w • word A (n+1) w := by
  induction n generalizing b c with
  | zero =>
    rw [sum_cons]
    simp [defect,train,trial,walk,multi,word]
  | succ n ih =>
    rw [defect_step,sum_cons]
    simp only [ih,word,multi,Fin.cons_zero,Fin.tail_cons,Finset.mul_sum,Matrix.mul_smul]

#print axioms choose_next
#print axioms survives
#print axioms defect_step
#print axioms expanded_multi
end Channel154

