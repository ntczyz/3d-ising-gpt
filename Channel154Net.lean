import Channel154Kernel
open Mirror150 Finset Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Channel154.Mixed
variable {X J Y : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    [Fintype Y]
variable {W : Sq X} {P : Y → X → ℝ} {U : X → Prop}
local notation "Family" => Y → List X → ℝ

def advance (W : Sq X) (P : Y → X → ℝ) (b : X → ℝ) (c : Family) (j k : X) :=
  b j*W j k-∑ s,c s [j]*P s k

def trim (c : Family) (j : X) : Family := fun s => shift (c s) j

def coefficient (W : Sq X) (P : Y → X → ℝ) :
    (n : ℕ) → (X → ℝ) → (Family) → (Fin (n+1) → X) → ℝ
  | 0, b, _, w => b (w 0)
  | n+1, b, c, w =>
    coefficient W P n (advance W P b c (w 0)) (trim c (w 0)) (Fin.tail w)

theorem choose (ok : Good W P U) (b : X → ℝ) (c : Family) (j : X)
    (hj : U j) (bj : b j≠0) :
    ∃ k, U k ∧ advance W P b c j k≠0 := by
  obtain ⟨v,hv,hs,h⟩ := ok j hj
  have eq : (∑ k,advance W P b c j k * v k) = b j * (W *ᵥ v) j := by
    simp only [advance,sub_mul,sum_sub_distrib,sum_mul,mul_assoc,←mul_sum]
    have e : (∑ k,∑ s,c s [j]*(P s k*v k)) = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro s _
      rw [←mul_sum]
      exact mul_eq_zero_of_right _ (congrFun hs s)
    rw [e,sub_zero]
    rfl
  by_contra! p
  apply mul_ne_zero bj h
  rw [←eq]
  apply sum_eq_zero
  intro k _
  by_cases u : U k
  · rw [p k u,zero_mul]
  · rw [hv k u,mul_zero]

theorem survives (ok : Good W P U) (n : ℕ) (b : X → ℝ) (c : Family) (j : X)
    (hj : U j) (bj : b j≠0) :
    ∃ w, coefficient W P n b c w≠0 := by
  induction n generalizing b c j with
  | zero => exact ⟨fun _ => j,bj⟩
  | succ n ih =>
    obtain ⟨k,hk,bk⟩ := choose ok b c j hj bj
    obtain ⟨w,e⟩ := ih _ (trim c j) k hk bk
    exact ⟨Fin.cons j w,by simpa only [coefficient,Fin.cons_zero,Fin.tail_cons] using e⟩

def net (W : Sq X) (A : X → Sq J) (n : ℕ) (b : X → ℝ) :=
  train W A (fun _ => 1) n b

def fit (W : Sq X) (A : X → Sq J) (P : Y → X → ℝ) (n : ℕ) (c : Family) :=
  ∑ s,∑ d∈range n,poly A (c s) (d+1) * net W A (n-1-d) (P s)

def gap (W : Sq X) (A : X → Sq J) (P : Y → X → ℝ) (n : ℕ)
    (b : X → ℝ) (c : Family) := net W A n b - fit W A P n c

theorem net_advance (W : Sq X) (A : X → Sq J) (P : Y → X → ℝ)
    (n : ℕ) (b : X → ℝ) (c : Family) (j : X) :
    net W A n (advance W P b c j) =
      b j • walk W A (fun _ => 1) (n+1) j - ∑ s,c s [j] • net W A n (P s) := by
  simp only [net,train,advance,walk,sub_smul,Finset.sum_smul,Finset.smul_sum,smul_smul,
    sum_sub_distrib]
  congr 1
  rw [sum_comm]

theorem fit_step (W : Sq X) (A : X → Sq J) (P : Y → X → ℝ)
    (n : ℕ) (c : Family) :
    fit W A P (n+1) c =
      ∑ i,A i * ((∑ s,c s [i] • net W A n (P s)) + fit W A P n (trim c i)) := by
  have each (s : Y) : ∑ d∈range (n+1),poly A (c s) (d+1) * net W A (n+1-1-d) (P s) =
      ∑ i,A i*(c s [i] • net W A n (P s) +
        ∑ d∈range n,poly A (trim c i s) (d+1) * net W A (n-1-d) (P s)) := by
    rw [sum_range_succ',add_comm]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,poly_step A (c s),Finset.sum_mul,
      mul_assoc,mul_add,sum_add_distrib,Finset.mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp [poly,word,shift]
    · rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [show n-(j+1)=n-1-j by omega]
      rfl
  rw [fit]
  simp only [each]
  rw [sum_comm]
  simp only [←Finset.mul_sum,sum_add_distrib,fit]

theorem gap_step (W : Sq X) (A : X → Sq J) (P : Y → X → ℝ)
    (n : ℕ) (b : X → ℝ) (c : Family) :
    gap W A P (n+1) b c =
      ∑ j,A j * gap W A P n (advance W P b c j) (trim c j) := by
  rw [gap,net,train,fit_step,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [gap,net_advance,←Matrix.mul_smul,←mul_sub,sub_add_eq_sub_sub]

theorem expanded (W : Sq X) (A : X → Sq J) (P : Y → X → ℝ)
    (n : ℕ) (b : X → ℝ) (c : Family) :
    gap W A P n b c = ∑ w,coefficient W P n b c w • word A (n+1) w := by
  induction n generalizing b c with
  | zero =>
    rw [sum_cons]
    simp [gap,fit,net,train,walk,coefficient,word]
  | succ n ih =>
    rw [gap_step,sum_cons]
    simp only [ih,word,coefficient,Fin.cons_zero,Fin.tail_cons,Finset.mul_sum,Matrix.mul_smul]

#print axioms choose
#print axioms survives
#print axioms fit_step
#print axioms expanded
end Channel154.Mixed

