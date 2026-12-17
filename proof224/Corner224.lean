import Order224
set_option autoImplicit false
namespace Release224
open Finset
variable {X : Type}
def four (a b c d : X) : Fin 4 → X :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _=>d)))

variable [AddCommGroup X] {F : X→ℝ} {D : ℝ}

def Stationary (F : X→ℝ) (D : ℝ) :=
  Positive (fun i j=>D-F (i-j)) ∧ F 0=0 ∧ ∀ x,F (-x)=F x

theorem nonneg (p : Stationary F D) (a : X) : 0≤F a := by
  have h := p.1 4 (four a 0 0 0) (four 1 (-1) 0 0)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,four,Fin.cases_zero,Fin.cases_succ,
    sub_self,zero_sub,sub_zero,p.2.2,p.2.1] at h
  linarith

theorem parallelogram (p : Stationary F D) (a b : X) :
    F (a+b)+F (a-b)≤2*F a+2*F b := by
  have h := p.1 4 (four (a+b) 0 a b) (four 1 1 (-1) (-1))
  have k : F (b-a)=F (a-b) := by rw [←neg_sub a b,p.2.2]
  have u : a-(a+b)= -b := by rw [sub_add_eq_sub_sub,sub_self,zero_sub]
  have v : b-(a+b)= -a := by rw [add_comm,sub_add_eq_sub_sub,sub_self,zero_sub]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,four,Fin.cases_zero,Fin.cases_succ,
    sub_self,zero_sub,sub_zero,add_sub_cancel_left,add_sub_cancel_right,
    k,u,v,p.2.2,p.2.1] at h
  linarith

theorem derivative (n : ℕ) (x : X) (k : Stationary F D) :
    F ((n+1) • x)-F (n • x)≤(2*(n:ℝ)+1)*F x := by
  induction n with
  | zero => simp [k.2.1]
  | succ n ih =>
    have u := parallelogram k ((n+1) • x) x
    rw [←succ_nsmul,show (n+1)•x-x=n•x by rw [succ_nsmul,add_sub_cancel_right]] at u
    push_cast
    linarith

theorem singleAxis (n : ℕ) (x : X) (k : Stationary F D) :
    F (n • x)≤(n:ℝ)^2*F x := by
  induction n with
  | zero => simp [k.2.1]
  | succ n ih =>
    push_cast
    linarith only [derivative n x k,ih]

theorem axisDiff (x : X) (n m : ℕ) (k : Stationary F D) :
    F (n•x - m•x)≤((n:ℝ)-m)^2*F x := by
  have sub_smul_of_le {u w : ℕ} (h : u≤w) : (w-u) • x=w • x-u • x := by
    apply eq_sub_iff_add_eq.mpr
    rw [←add_smul,Nat.sub_add_cancel h]
  rcases le_total m n with a|a
  · have z := singleAxis (n-m) x k
    rw [sub_smul_of_le a,Nat.cast_sub a] at z
    exact z
  · have z := singleAxis (m-n) x k
    rw [sub_smul_of_le a,Nat.cast_sub a,←neg_sub (n•x),k.2.2] at z
    linarith

theorem cross (a b c : X) (p : Stationary F D) (i : F (a+b)=F (a-b))
    (j : F (a+b+c)=F (a+b-c)) : F (a+b+c)≤F a+F b+F c := by
  linarith only [parallelogram p a b,parallelogram p (a+b) c,i,j]

#print axioms nonneg
#print axioms parallelogram
#print axioms derivative
#print axioms singleAxis
#print axioms axisDiff
#print axioms cross
end Release224
