import Bridge153Iso
open scoped Matrix BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151
noncomputable section
namespace Bridge153
variable {I : Type*} [Fintype I] [DecidableEq I]

def scalarBack (h l : ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => l + h * scalarBack h l r

def scalarStep (h l : ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => h + l * scalarBack h l r

def scalar (t : ℝ) (R : ℕ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x =>
    let a := scalar t R n x
    let b := scalar t R n (t*x)
    scalarStep ((a+b)/2) ((a-b)/2) R

theorem scalar_two (t : ℝ) (n : ℕ) (x : ℝ) :
    scalar t 2 (n+1) x = (scalar t 2 n x + scalar t 2 n (t*x))/2 +
      ((scalar t 2 n x - scalar t 2 n (t*x))/2)^2 := by
  rw [scalar]
  simp [scalarStep,scalarBack,sq]

theorem single_feedback (h l : ℝ) (n : ℕ) :
    feedback (h • (1 : Sq I)) (l • (1 : Sq I)) n = scalarBack h l n • (1 : Sq I) := by
  induction n with
  | zero => simp [feedback,scalarBack]
  | succ n ih =>
    rw [feedback,scalarBack,ih,smul_mul_assoc,one_mul,smul_smul,add_smul]

theorem single_step (h l : ℝ) (n : ℕ) :
    pairStep (h • (1 : Sq I)) (l • (1 : Sq I)) n = scalarStep h l n • (1 : Sq I) := by
  cases n with
  | zero => simp [pairStep,scalarStep]
  | succ n =>
    rw [pairStep_succ,single_feedback,smul_mul_assoc,one_mul,smul_smul]
    exact (add_smul h (l*scalarBack h l n) (1 : Sq I)).symm

theorem scalar_matrix (t : ℝ) (R n : ℕ) (x : ℝ) :
    iterate t R n (x • (1 : Sq I)) = scalar t R n x • (1 : Sq I) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [iterate,scalar,smul_smul,ih,avg,diff,←add_smul,←sub_smul,
      div_eq_inv_mul,one_div,mul_one,single_step]

theorem auxiliary_test (R : ℕ) (u : List I) (all : ∀ i,i∈u) (nd : u.Nodup) (t q z : ℝ) :
    test R u (T t q ∅) z = scalar t R u.length z := by
  have e := isolated R u all nd (1 : Mat I) t q z
  rw [scalar_matrix] at e
  have v := congrArg (fun X : Mat I => X plus plus) e
  rw [first_return_sum]
  simpa only [compressed,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    one_pow,Matrix.one_apply_eq,mul_one] using v

theorem scalar_words (R : ℕ) (u : List I) (all : ∀ i,i∈u) (nd : u.Nodup) (t q z : ℝ) :
    scalar t R u.length z =
      ∑ γ ∈ words R u, z^travel γ * weight (T t q ∅) plus plus γ := by
  rw [←auxiliary_test R u all nd _ q,first_return_sum]

theorem scalar_triangle (R : ℕ) (t x : ℝ) (n a : ℕ) :
    scalar t R (n+1) (t^a*x) =
      scalarStep ((scalar t R n (t^a*x) + scalar t R n (t^(a+1)*x))/2)
        ((scalar t R n (t^a*x) - scalar t R n (t^(a+1)*x))/2) R := by
  rw [scalar,pow_succ',mul_assoc]

theorem matrix_triangle (R : ℕ) (t : ℝ) (X : Sq I) (n a : ℕ) :
    iterate t R (n+1) (t^a • X) =
      pairStep (avg (iterate t R n (t^a • X)) (iterate t R n (t^(a+1) • X)))
        (diff (iterate t R n (t^a • X)) (iterate t R n (t^(a+1) • X))) R := by
  rw [iterate,pow_succ',mul_smul]

#print axioms scalar_two
#print axioms scalar_matrix
#print axioms auxiliary_test
#print axioms scalar_words
#print axioms scalar_triangle
#print axioms matrix_triangle
end Bridge153
