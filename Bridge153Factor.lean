import Bridge153Scalar
open scoped Matrix BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151
noncomputable section
namespace Bridge153
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {M : Mat (I ⊕ J)}

theorem factor_readout (R : ℕ) (u : List I) (all : ∀ i,i∈u) (w : List J)
    (B : Mat I) (X : Mat J) (z : ℝ)
    (hM : ∀ x y, M x y = B (x ∘ Sum.inl) (y ∘ Sum.inl) * X (x ∘ Sum.inr) (y ∘ Sum.inr)) :
    test R (order u w) M z = process R (compressed R u B X z) w plus plus := by
  have st : glue (series (z • B) X atom) = z • M := by
    rw [series_atom]
    ext
    simp only [glue,Matrix.smul_apply,smul_eq_mul,hM,mul_assoc]
  rw [test,order,Restart151.process_append,←st,←glue_run valid_atom,
    series_restrict R u all,plug_suffix,plug_entry,if_pos ⟨rfl,rfl⟩]
  rfl

theorem isolated_factor (R : ℕ) (u : List I) (all : ∀ i,i∈u) (nd : u.Nodup) (w : List J)
    (t q z : ℝ) (X : Mat J)
    (hM : ∀ x y, M x y = T t q ∅ (x ∘ Sum.inl) (y ∘ Sum.inl) * X (x ∘ Sum.inr) (y ∘ Sum.inr)) :
    test R (order u w) M z = process R (iterate t R u.length (z • X)) w plus plus := by
  rw [factor_readout R u all w _ _ z hM,isolated R u all nd]

theorem compressed_eigen (R : ℕ) (u : List I) (B : Mat I)
    {X : Mat J} {v : Config J → ℝ} {x : ℝ} (z : ℝ) (h : X *ᵥ v = x • v) :
    compressed R u B X z *ᵥ v = test R u B (z*x) • v := by
  have e (n : ℕ) : X^n *ᵥ v = (x^n) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,←Matrix.mulVec_mulVec,h,Matrix.mulVec_smul,ih,smul_smul,pow_succ']
  funext i
  rw [first_return_sum]
  simp only [compressed,Matrix.mulVec,Matrix.dotProduct,Matrix.sum_apply,
    Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [mul_assoc,←mul_sum]
  have en : (∑ j, (X^travel w) i j * v j) = x^travel w * v i := congrFun (e (travel w)) i
  rw [en,mul_pow]
  ring

theorem iterate_eigen (R n : ℕ) {X : Mat J} {v : Config J → ℝ} {x : ℝ}
    (t z : ℝ) (h : X *ᵥ v = x • v) :
    iterate t R n (z • X) *ᵥ v = scalar t R n (z*x) • v := by
  have e := compressed_eigen R (List.finRange n) (T t 1 ∅) z h
  rw [isolated R _ List.mem_finRange (List.nodup_finRange n),
    auxiliary_test R _ List.mem_finRange (List.nodup_finRange n),List.length_finRange] at e
  exact e

#print axioms factor_readout
#print axioms isolated_factor
#print axioms compressed_eigen
#print axioms iterate_eigen
end Bridge153
