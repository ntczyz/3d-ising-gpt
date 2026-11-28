import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace BesselRank104
open BigOperators Polynomial Finset

/-- Clear all shift denominators at once for the square-lattice return sequence. -/
def top (j : ℕ) : ℝ[X] :=
  ∏ k ∈ range j, (2*(2*X+C (2*(k:ℝ)+1)))^2
def tail (m j : ℕ) : ℝ[X] :=
  ∏ k ∈ (range m).filter (j≤·), (X+C ((k:ℝ)+1))^2
def cleared (m : ℕ) (c : ℕ → ℝ) :=
  ∑ j ∈ range (m+1), C (c j)*top j*tail m j

theorem last_zero (m j : ℕ) (h : j<m) :
    (tail m j).eval (-(m:ℝ))=0 := by
  simp only [tail,eval_prod,eval_pow,eval_add,eval_X,eval_C]
  apply Finset.prod_eq_zero (i:=m-1)
  · simp; omega
  · have h1 : (m-1:ℕ)+1=m := by omega
    have eq : ((m-1:ℕ):ℝ)+1=m := by exact_mod_cast h1
    rw [eq]; ring

theorem top_nonzero (m : ℕ) : (top m).eval (-(m:ℝ)) ≠ 0 := by
  simp only [top,eval_prod,eval_pow,eval_mul,eval_add,eval_C,eval_X,eval_ofNat]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  apply pow_ne_zero
  apply mul_ne_zero (by norm_num)
  have lt : (k:ℝ)+1≤m := by exact_mod_cast (show k+1≤m from mem_range.mp hk)
  linarith

theorem isolate (m : ℕ) (c : ℕ → ℝ) (zero : cleared m c=0) : c m=0 := by
  have eq := congrArg (fun p : ℝ[X] => p.eval (-(m:ℝ))) zero
  simp only [cleared,eval_finset_sum,eval_mul,eval_C,eval_zero] at eq
  rw [Finset.sum_range_succ] at eq
  have early : ∑ j ∈ range m, c j*(top j).eval (-(m:ℝ))*(tail m j).eval (-(m:ℝ)) = 0 :=
    sum_eq_zero (fun j hj => by rw [last_zero m j (mem_range.mp hj),mul_zero])
  have emp : (range m).filter (m≤·)=∅ := by ext k; simp
  rw [early,zero_add] at eq
  simp [tail,emp] at eq
  exact eq.resolve_right (top_nonzero m)

def b (n : ℕ) := (2*n).choose n
def a (n : ℕ) := (b n:ℝ)^2
def den (n j : ℕ) : ℝ := ∏ k ∈ range j, ((n:ℝ)+((k:ℝ)+1))^2

theorem binom_step (n : ℕ) : (n+1)*b (n+1)=2*(2*n+1)*b n := by
  unfold b
  rw [mul_comm (n+1),show 2*(n+1)=2*n+2 by omega,Nat.choose_succ_right_eq,←Nat.choose_mul_succ_eq]
  have h := Nat.choose_mul_succ_eq (2*n) n
  rw [show 2*n+1-n=n+1 by omega] at h
  nlinarith only [h]

theorem shifted (n j : ℕ) : a (n+j)*den n j=a n*(top j).eval (n:ℝ) := by
  induction j with
  | zero => simp [den,top]
  | succ j ih =>
    have eq : ((n:ℝ)+j+1)*(b (n+j+1):ℝ) = 2*(2*((n:ℝ)+j)+1)*(b (n+j):ℝ) := by
      exact_mod_cast binom_step (n+j)
    have sq := congrArg (fun x : ℝ => x^2) eq
    have step : a (n+(j+1))*((n:ℝ)+((j:ℝ)+1))^2 =
        a (n+j)*(2*(2*(n:ℝ)+(2*(j:ℝ)+1)))^2 := by
      unfold a
      rw [←Nat.add_assoc]
      linear_combination sq
    simp only [den,top,Finset.prod_range_succ,eval_mul,eval_pow,eval_add,eval_X,eval_C,eval_ofNat]
    change _ * (den n j * _) = a n * ((top j).eval (n:ℝ)*_)
    rw [←mul_assoc, mul_right_comm, step, mul_right_comm, ih, mul_assoc]

theorem common (n j m : ℕ) (h : j≤m) :
    den n j*(tail m j).eval (n:ℝ)=den n m := by
  have parts := Finset.prod_filter_mul_prod_filter_not (range m) (fun k => k<j)
    (fun k => ((n:ℝ)+((k:ℝ)+1))^2)
  have pref : (range m).filter (·<j)=range j := by ext k; simp; omega
  simp only [not_lt,pref] at parts
  simpa only [den,tail,eval_prod,eval_pow,eval_add,eval_X,eval_C] using parts

theorem no_constant_rec (m : ℕ) (c : ℕ → ℝ)
    (rec : ∀ n : ℕ, ∑ j ∈ range (m+1), c j*a (n+j)=0) : c m=0 := by
  apply isolate
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℝ))).mono
  rintro _ ⟨n,rfl⟩
  change (cleared m c).eval (n:ℝ)=0
  have non : a n≠0 := by
    have hb : 0<b n := Nat.choose_pos (by omega : n≤2*n)
    unfold a
    positivity
  apply (mul_left_cancel₀ non)
  rw [mul_zero]
  simp only [cleared,eval_finset_sum,eval_mul,eval_C,Finset.mul_sum]
  calc
    _ = ∑ j ∈ range (m+1), (c j*a (n+j))*den n m := by
      apply sum_congr rfl
      intro j hj
      have hj' : j≤m := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [←common n j m hj',←mul_assoc,←mul_assoc]
      have sh := shifted n j
      linear_combination -(c j*(tail m j).eval (n:ℝ))*sh
    _ = 0 := by rw [←Finset.sum_mul,rec,zero_mul]

end BesselRank104





