import Rows188

/-! Exact integer calculator and finite-window uniqueness.
    The input arrays are checked against the independently computed physical
    arrays in Pin188.py. No external data are trusted as Lean proofs. -/
namespace Certificate188
open Transfer188 Rows188

def block (f : ℕ → ℤ) (n : ℕ) : ℕ → List ℤ
  | 0 => []
  | k+1 => f n :: block f (n+1) k

theorem block_eq (f g : ℕ → ℤ) (n k : ℕ)
    (h : block f n k = block g n k) :
    ∀ j, n ≤ j → j < n+k → f j = g j := by
  induction k generalizing n with
  | zero => intros; omega
  | succ k ih =>
    simp only [block,List.cons.injEq] at h
    intro j h1 h2
    by_cases eq : n=j
    · subst j; exact h.1
    · exact ih (n+1) h.2 j (by omega) (by omega)

def w8 : List ℤ := [-1256,5040,43080,212904,611030,1025290,993138,514998,110904]
def w10 : List ℤ := [-18224,70748,688495,4412927,18409016,49446748,85926890,95974930,66535496,26074600,4419488]
def row8 : List ℤ := [-1232,3784,51904,356008,1740030,6664224,21243592,58774448,145395020,328616896,689575024,1359954880,2544666322,4551444552]
def row10 : List ℤ := [-17448,52548,811767,6672432,40456462,192841564,757734847,2549548280,7564886396,20243766764,49708597935,113517157328,243663162346,495799131388,962945506839,1795291879064,3228095028392]
def diag12 : List ℤ := [784056,13112318,122336544,876025964,5004207528,23562076234,94370660568,330316358920,1032824443504,2935994411942,7695195665024,18807650689516,43260712543368,94357150774298]

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem table8 : block (model w8 24 0) 0 14 = row8 := by decide
theorem table10 : block (model w10 776 24) 0 17 = row10 := by decide

/-- These versions only assume the unshifted forward transfer recurrence. -/
theorem all8 (f : ℕ → ℤ) (input : block f 0 14 = row8)
    (late : ∀ n, dif f 9 (n+4+1) = 0) :
    ∀ j, f j = model w8 24 0 j := by
  refine certify f 4 (by decide) w8 24 0 (by decide) ?_ late
  exact fun j hj => block_eq _ _ 0 14 (input.trans table8.symm) j (Nat.zero_le j) hj

theorem all10 (f : ℕ → ℤ) (input : block f 0 17 = row10)
    (late : ∀ n, dif f 11 (n+5+1) = 0) :
    ∀ j, f j = model w10 776 24 j := by
  refine certify f 5 (by decide) w10 776 24 (by decide) ?_ late
  exact fun j hj => block_eq _ _ 0 17 (input.trans table10.symm) j (Nat.zero_le j) hj

/-- The difference triangle on explicit integer data. -/
def delta : List ℤ → List ℤ
  | a::b::w => (a-b)::delta (b::w)
  | _ => []

def run : ℕ → List ℤ → List ℤ
  | 0,w => w
  | k+1,w => run k (delta w)

theorem delta_block (f : ℕ → ℤ) (n k : ℕ) :
    delta (block f n (k+1)) = block (fun i => f i - f (i+1)) n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [block,block,delta,block,← ih]
    rfl

theorem swap_step (f : ℕ → ℤ) (n k : ℕ) :
    dif (fun i => f i - f (i+1)) k n = dif f (k+1) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [dif,ih,ih]; rfl

theorem run_block (f : ℕ → ℤ) (n k : ℕ) :
    run k (block f n (k+1)) = [dif f k n] := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [run,delta_block,ih,swap_step]

theorem eight_only_positive : run 9 (0::row8.tail.take 9) = [1256] := by decide
theorem ten_only_positive : run 11 (0::row10.tail.take 11) = [17960] := by decide
theorem diagonal_twelve : run 13 diag12 = [1200] := by decide
theorem check12 (f : ℕ → ℤ) (h : block f 1 14 = diag12) :
    dif f 13 1 + 13 * 24 = 1512 := by
  have hh := run_block f 1 13
  rw [h,diagonal_twelve] at hh
  simp only [List.cons.injEq] at hh
  rw [← hh.1]
  decide

#print axioms table8
#print axioms table10
#print axioms all8
#print axioms all10
#print axioms run_block
#print axioms eight_only_positive
#print axioms ten_only_positive
#print axioms check12
end Certificate188
