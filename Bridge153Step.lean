import Bridge153Read
open scoped Matrix BigOperators
open Finset Mirror150 Return150
noncomputable section
namespace Bridge153
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def avg (A B : Sq β) := (1/2 : ℝ) • (A+B)
def diff (A B : Sq β) := (1/2 : ℝ) • (A-B)

def feedback (H L : Sq β) : ℕ → Sq β
  | 0 => 0
  | n+1 => L + H * feedback H L n

def pairStep (H L : Sq β) : ℕ → Sq β
  | 0 => 0
  | n+1 => H + L * feedback H L n

def iterate (t : ℝ) (R : ℕ) : ℕ → Sq β → Sq β
  | 0, X => X
  | n+1, X =>
    let A := iterate t R n X
    let B := iterate t R n (t • X)
    pairStep (avg A B) (diff A B) R

theorem feedback_sum (H L : Sq β) (n : ℕ) :
    feedback H L n = ∑ r ∈ range n, H^r * L := by
  induction n with
  | zero => simp [feedback]
  | succ n ih =>
    rw [feedback,ih,sum_range_succ',Finset.mul_sum]
    simp only [pow_succ',mul_assoc,pow_zero,one_mul,add_comm]

theorem pairStep_succ (H L : Sq β) (n : ℕ) :
    pairStep H L (n+1) = H + L * feedback H L n := rfl

theorem pairStep_sum (H L : Sq β) (n : ℕ) :
    pairStep H L (n+1) = H + ∑ r ∈ range n, L * H^r * L := by
  rw [pairStep_succ,feedback_sum,Finset.mul_sum]
  simp only [mul_assoc]

theorem pairStep_two (H L : Sq β) :
    pairStep H L 2 = H + L^2 := by simp [pairStep,feedback,sq]

variable {P N : Matrix α β ℝ} {M : Sq α} {A B H L : Sq β} {p : α → Bool}

theorem change_basis (a : M * (P+N) = (P+N) * A)
    (b : M * (P-N) = (P-N) * B) :
    M * P = P * avg A B + N * diff A B ∧
    M * N = P * diff A B + N * avg A B := by
  rw [Matrix.mul_add,Matrix.add_mul] at a
  rw [Matrix.mul_sub,Matrix.sub_mul] at b
  constructor <;> ext i j <;>
    have x := congrArg (fun Z : Matrix α β ℝ => Z i j) a <;>
    have y := congrArg (fun Z : Matrix α β ℝ => Z i j) b <;>
    simp only [avg,diff,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at x y ⊢ <;> linarith only [x,y]

theorem block_return (hp : gate p * P=P) (hn : gate p * N=0)
    (a : M * P = P * H + N * L) (b : M * N = P * L + N * H) (R : ℕ) :
    cut M p R * P = P * pairStep H L R := by
  have ep : gate (off p) * P=0 := by
    have e := congrArg (fun Z : Sq α => Z * P) (partition p)
    simp only [Matrix.add_mul,hp,Matrix.one_mul] at e
    exact (add_left_cancel (e.trans (add_zero P).symm))
  have en : gate (off p) * N=N := by
    have e := congrArg (fun Z : Sq α => Z * N) (partition p)
    simpa only [Matrix.add_mul,hn,Matrix.one_mul,zero_add] using e
  have go (n : ℕ) :
      visit M p n * P = P * pairStep H L n + N * feedback H L n := by
    induction n with
    | zero => simp [visit,pairStep,feedback]
    | succ n ih =>
      rw [Return150.step,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,
        hp,ih,Matrix.mul_assoc,Matrix.mul_add,←Matrix.mul_assoc,ep,Matrix.zero_mul,
        zero_add,←Matrix.mul_assoc (gate (off p)) N,en,a,←Matrix.mul_assoc M N,b,Matrix.add_mul,
        Matrix.mul_assoc,Matrix.mul_assoc,pairStep_succ,feedback,Matrix.mul_add,Matrix.mul_add]
      abel
  rw [cut,Matrix.mul_assoc,go,Matrix.mul_add,←Matrix.mul_assoc,hp,
    ←Matrix.mul_assoc,hn,Matrix.zero_mul,add_zero]

#print axioms pairStep_sum
#print axioms pairStep_two
#print axioms change_basis
#print axioms block_return
end Bridge153
