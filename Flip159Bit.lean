import Flip159Wire
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner158
open scoped Matrix BigOperators
noncomputable section
namespace Flip159
variable {n : ℕ}

/-- Sign product of the pair touched by the ith gate. -/
def productBit (c : U) : (n : ℕ) → Fin n → L n → ℝ
  | 0 => Fin.elim0
  | 1 => fun _ w => A c*parity w*r (w 0)
  | _+2 => Fin.cases (fun w => A c*parity w*r (w 0))
      (fun i w => s (w i.castSucc)*r (w i.succ))

theorem bit_zero (c : U) (w : L (n+1)) :
    productBit c (n+1) 0 w=A c*parity w*r (w 0) := by cases n <;> simp [productBit]

theorem bit_succ (c : U) (i : Fin (n+1)) (w : L (n+2)) :
    productBit c (n+2) i.succ w=s (w i.castSucc)*r (w i.succ) := by simp [productBit]

theorem bit_sq (c : U) (i : Fin n) (w : L n) : productBit c n i w ^ 2=1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [bit_zero,mul_pow,mul_pow,parity_sq,r_sq,A_sr,mul_pow,s_sq,r_sq]
      norm_num
    cases n with
    | zero => exact Fin.elim0 j
    | succ n => rw [bit_succ,mul_pow,s_sq,r_sq,mul_one]

/-- Carry a single sign along an ordered sequence of pair products. -/
def propagate : (n : ℕ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0,_,_ => Fin.elim0
  | n+1,b,p => Fin.cons (-(p 0)*b) (propagate n (-(p 0)*b) (Fin.tail p))

theorem propagate_rule {b : ℝ} {p f : Fin n → ℝ}
    (h : ∀ i,f i= -(p i)*before b f i) : propagate n b p=f := by
  induction n generalizing b with
  | zero => funext i;exact Fin.elim0 i
  | succ n ih =>
    have e : f 0= -(p 0)*b := by simpa only [before_zero] using h 0
    have q : propagate n (f 0) (Fin.tail p)=Fin.tail f := by
      refine ih (fun i => ?_)
      have d := h i.succ
      rw [before_succ] at d
      have g : before (f 0) (Fin.tail f) i=f i.castSucc := by
        rw [←before_cons b (f 0) (Fin.tail f) i,Fin.cons_self_tail,before_succ]
      rw [g]
      exact d
    rw [propagate,←e,q,Fin.cons_self_tail]

#print axioms bit_sq
#print axioms propagate_rule
end Flip159
