import Channel154Failure
open scoped Matrix BigOperators
open Finset Channel154 Mirror150
noncomputable section
namespace Corner155
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
local notation "Coeffs" => X → List X → ℝ

def gap (W : Sq X) (A B : X → Sq J) (S : Finset X) (n : ℕ) (b : X → ℝ) (c : Coeffs) :=
  train W A B n b - ∑ s ∈ S,trial W A s (c s) (delayed W A B) n

theorem gap_step (W : Sq X) (A B : X → Sq J) (S : Finset X)
    (n : ℕ) (b : X → ℝ) (c : Coeffs) :
    gap W A B S (n+1) b c =
      ∑ j,A j * gap W A B S n (follow W S b c j) (tailRule c j) := by
  rw [gap,train]
  simp only [trial_step,one_later]
  rw [sum_comm (s:=S),←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [gap,train_follow,←Finset.mul_sum,sum_add_distrib,←Matrix.mul_smul,←mul_sub,
    sub_add_eq_sub_sub]
  rfl

theorem expand_gap (W : Sq X) (A B : X → Sq J) (S : Finset X)
    (n : ℕ) (b : X → ℝ) (c : Coeffs) :
    gap W A B S n b c =
      ∑ w,multi W S n b c w • (word A (n+1) w * B (w (Fin.last n))) := by
  induction n generalizing b c with
  | zero =>
    rw [Channel154.sum_cons]
    simp [gap,train,trial,walk,multi,word,show Fin.last 0=0 from rfl]
  | succ n ih =>
    rw [gap_step,Channel154.sum_cons]
    simp only [ih,word,multi,Fin.cons_zero,Fin.tail_cons,Finset.mul_sum,Matrix.mul_smul,
      show Fin.last (n+1)=(Fin.last n).succ from rfl,Fin.cons_succ,mul_assoc]

theorem walk_action (W : Sq X) (A B : X → Sq J) (v : J → ℝ) (n : ℕ) (o : X) :
    walk W A B n o *ᵥ v = observed (transfer W A) o (fun p => (B p.1 *ᵥ v) p.2) n := by
  induction n generalizing o with
  | zero => funext i; simp [observed,walk]
  | succ n ih =>
    rw [walk,sum_action]
    simp only [scale_action,←Matrix.mulVec_mulVec,ih]
    funext i
    rw [observed,pow_succ',←Matrix.mulVec_mulVec]
    let h := fun p : X×J => (B p.1 *ᵥ v) p.2
    change _ = ∑ a, transfer W A (o,i) a * (transfer W A^n *ᵥ h) a
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,transfer,
      Matrix.mulVec,Matrix.dotProduct,mul_assoc,mul_sum,observed,h]

theorem try_action (W : Sq X) (A B : X → Sq J) (n : ℕ) (s : X) (v : J → ℝ)
    (c : List X → ℝ) :
    trial W A s c (delayed W A B) n *ᵥ v =
      ∑ d ∈ range n,poly A c (d+1) *ᵥ observed (transfer W A) s
        (fun p => (B p.1 *ᵥ v) p.2) (n-d) := by
  rw [trial,sum_action]
  apply sum_congr rfl
  intro d hd
  have k := mem_range.mp hd
  rw [one_later,show n-1-d+1=n-d by omega,←Matrix.mulVec_mulVec,walk_action]

#print axioms expand_gap
#print axioms walk_action
#print axioms try_action
end Corner155
