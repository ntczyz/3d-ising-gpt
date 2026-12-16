import Mathlib.Data.Real.Basic

/-! Insert a distinguished axial step into each of two outward paths.
The cut position is read from the first axial step of the second path. -/
namespace Meet190
variable {V : Type*} [AddCommGroup V]
def lead (e : V) (a : ℕ → V) : ℕ → V
  | 0 => 0
  | i+1 => e + a i
def delay (e : V) (b : ℕ → V) (j : ℕ) : ℕ → V
  | 0 => 0
  | i+1 => if i<j then b (i+1) else e + b i

theorem lead_next (e : V) (a : ℕ → V) (i : ℕ) : lead e a (i+1)=e+a i := rfl
theorem delay_next (e : V) (b : ℕ → V) (j i : ℕ) :
    delay e b j (i+1)=(if i<j then b (i+1) else e+b i) := rfl

def meet (a b : ℕ → V) (m : ℕ) :=
  a m=b m ∧ ∀ k, 0<k → k<m → a k ≠ b k

theorem first (e : V) (a b : ℕ → V) (j r : ℕ) (h : j≤r)
    (separated : ∀ i, i<j → e + a i ≠ b (i+1)) :
    meet (lead e a) (delay e b j) (r+1) ↔
    a r=b r ∧ ∀ i, j≤i → i<r → a i ≠ b i := by
  unfold meet
  rw [lead_next,delay_next,if_neg (not_lt.mpr h),add_right_inj]
  apply and_congr_right
  intro _
  constructor
  · intro u i v w
    have d := u (i+1) (by omega) (by omega)
    rw [lead_next,delay_next,if_neg (not_lt.mpr v)] at d
    exact fun q => d (by rw [q])
  · intro u i lo hi
    cases i with
    | zero => omega
    | succ i =>
      rw [lead_next,delay_next]
      split
      · exact separated i (by assumption)
      · exact fun d => u i (by omega) (by omega) (add_left_cancel d)

theorem separated_by_coordinate (e : V) (a b : ℕ → V) (j : ℕ) (axis : V → ℤ)
    (pos : ∀ i, 0<axis (e+a i)) (zero : ∀ k, k≤j → axis (b k)=0) :
    ∀ i, i<j → e + a i ≠ b (i+1) := by
  intro i h q
  have t := pos i
  rw [q,zero _ h] at t
  exact (lt_irrefl _ t)

theorem recover_cut (e : V) (b : ℕ → V) (j : ℕ) (axis : V → ℤ)
    (pos : 0<axis (e+b j)) (zero : ∀ k, k≤j → axis (b k)=0) :
    0 < axis (delay e b j (j+1)) ∧
    ∀ i, i<j → axis (delay e b j (i+1))=0 := by
  rw [delay_next,if_neg (lt_irrefl _)]
  refine ⟨pos,?_⟩
  intro i h
  rw [delay_next,if_pos h,zero _ h]

theorem recover_paths (e : V) (a b c d : ℕ → V) (j : ℕ)
    (h : lead e a=lead e c) (k : delay e b j=delay e d j)
    (zero : b 0=d 0) : a=c ∧ b=d := by
  constructor
  · funext i
    have g := congrFun h (i+1)
    rw [lead_next,lead_next] at g
    exact add_left_cancel g
  · funext i
    by_cases u : j≤i
    · have g := congrFun k (i+1)
      rw [delay_next,delay_next,if_neg (not_lt.mpr u),if_neg (not_lt.mpr u)] at g
      exact add_left_cancel g
    cases i with
    | zero => exact zero
    | succ i =>
      have g := congrFun k (i+1)
      rw [delay_next,delay_next,if_pos (by omega),if_pos (by omega)] at g
      exact g

#print axioms first
#print axioms separated_by_coordinate
#print axioms recover_cut
#print axioms recover_paths
end Meet190
