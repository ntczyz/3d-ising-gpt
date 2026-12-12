import ReturnTest150
open Finset Mirror150 Tile148 Pauli149 IsingPair150
open scoped Matrix BigOperators
noncomputable section
namespace Return150
variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

def Flow (A : ℝ → Sq J) := ∀ i j, Continuous fun z => A z i j
variable {A B : ℝ → Sq J}

theorem constant (K : Sq J) : Flow fun _ => K := fun _ _ => continuous_const
theorem times (a : Flow A) (b : Flow B) : Flow (fun z => A z * B z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ fun k _ => (a i k).mul (b k j)

theorem step_flow (a : Flow A) (p : J → Bool) (n : ℕ) :
    Flow (fun z => cut (A z) p n) := by
  apply times (constant _)
  induction n with
  | zero =>
    have f : (fun z => visit (A z) p 0) = fun _ => (0 : Sq J) := by
      funext _; simp [visit]
    rw [f]; exact constant _
  | succ n ih =>
    intro i j
    simp only [step,Matrix.add_apply]
    exact ((times a (constant (gate p))) i j).add
      ((times (times a (constant (gate (off p)))) ih) i j)

theorem continuous_test (M : Mat I) (n : ℕ) (l : List I) :
    Continuous (fun z => test n l M z) := by
  have f (l : List I) (G : ℝ → Mat I) (g : Flow G) : Flow (fun z => process n (G z) l) := by
    induction l generalizing G with
    | nil => exact g
    | cons i _ ih => exact ih _ (step_flow g (pin i) n)
  refine f l (fun z => z • M) ?_ plus plus
  exact fun _ _ => continuous_id.mul continuous_const

structure Below (X Y : Sq J) : Prop where
  nn : Positive X
  le : ∀ i j, X i j ≤ Y i j

variable {X Y U V : Sq J}
theorem self (a : Positive X) : Below X X := ⟨a,fun _ _ => le_rfl⟩

theorem cmp_mul (a : Below X Y) (b : Below U V) : Below (X*U) (Y*V) := by
  refine ⟨positive_mul a.nn b.nn,?_⟩
  intro i j
  apply sum_le_sum
  intro k _
  exact mul_le_mul (a.le _ _) (b.le _ _) (b.nn _ _) ((a.nn _ _).trans (a.le _ _))

theorem cmp_visit (a : Below X Y) (p : J → Bool) (n : ℕ) :
    Below (visit X p n) (visit Y p n) := by
  induction n with
  | zero =>
    simp only [visit,range_zero,sum_empty]
    exact self (fun _ _ => le_rfl)
  | succ n ih =>
    rw [step,step]
    have b := cmp_mul a (self (positive_gate p))
    have c := cmp_mul (cmp_mul a (self (positive_gate (off p)))) ih
    exact ⟨fun i j => add_nonneg (b.nn i j) (c.nn i j),
           fun i j => add_le_add (b.le i j) (c.le i j)⟩

theorem cmp_cut (a : Below X Y) {o : J} (strict : X o o < Y o o)
    (p : J → Bool) (ok : p o=true) (n : ℕ) :
    Below (cut X p (n+1)) (cut Y p (n+1)) ∧ cut X p (n+1) o o < cut Y p (n+1) o o := by
  refine ⟨cmp_mul (self (positive_gate p)) (cmp_visit a _ _),?_⟩
  have c := cmp_mul (cmp_mul a (self (positive_gate (off p)))) (cmp_visit a p n)
  simp only [cut,gate,Matrix.diagonal_mul,ok,ite_true,one_mul,step,Matrix.add_apply]
  apply add_lt_add_of_lt_of_le _ (c.le o o)
  simpa [gate,Matrix.mul_diagonal,ok] using strict

theorem strict_test (M : Mat I) (m : ∀ i j, 0<M i j) (n : ℕ) (l : List I)
    {x y : ℝ} (hx : 0≤x) (lt : x<y) :
    test (n+1) l M x < test (n+1) l M y := by
  have k (l : List I) (U V : Mat I) (a : Below U V) (s : U plus plus < V plus plus) :
      process (n+1) U l plus plus < process (n+1) V l plus plus := by
    induction l generalizing U V with
    | nil => exact s
    | cons i _ ih =>
      obtain ⟨a',s'⟩ := cmp_cut a s (pin i) rfl n
      exact ih _ _ a' s'
  exact k l (x • M) (y • M)
    ⟨fun i j => mul_nonneg hx (m i j).le,
     fun i j => mul_le_mul_of_nonneg_right lt.le (m i j).le⟩
    (mul_lt_mul_of_pos_right lt (m _ _))

theorem unique_root (M : Mat I) (m : ∀ i j, 0<M i j) (n : ℕ) (l : List I)
    {x y : ℝ} (hx : 0<x) (hy : 0<y) (ex : test (n+1) l M x=1) (ey : test (n+1) l M y=1) :
    x=y := by
  rcases lt_trichotomy x y with e|e|e
  · exact (ne_of_lt (strict_test _ m n l hx.le e) (ex.trans ey.symm)).elim
  · exact e
  · exact (ne_of_lt (strict_test _ m n l hy.le e) (ey.trans ex.symm)).elim

#print axioms continuous_test
#print axioms strict_test
#print axioms unique_root
end Return150
