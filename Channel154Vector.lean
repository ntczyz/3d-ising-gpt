import Channel154Physical
open Mirror150 Finset Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {X J I : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

def transfer (W : Sq X) (A : X → Sq J) : Sq (X×J) :=
  fun p s => W p.1 s.1 * A s.1 p.2 s.2

def observed (M : Sq (X×J)) (o : X) (b : X×J → ℝ) (n : ℕ) (i : J) :=
  (M^n *ᵥ b) (o,i)

theorem column (W : Sq X) (A : X → Sq J) (B : X → Sq J) (k : J)
    (n : ℕ) (o : X) (i : J) :
    observed (transfer W A) o (fun p => B p.1 p.2 k) n i = walk W A B n o i k := by
  induction n generalizing o i with
  | zero => simp [observed,walk]
  | succ n ih =>
    rw [observed,pow_succ',←Matrix.mulVec_mulVec,walk]
    let b := fun p : X×J => B p.1 p.2 k
    have e (a : X) (x : J) :
        (transfer W A^n *ᵥ b) (a,x) = walk W A B n a x k := ih a x
    change (∑ j, transfer W A (o,i) j * (transfer W A^n *ᵥ b) j) = _
    rw [Fintype.sum_prod_type]
    simp only [transfer,e,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,mul_sum,mul_assoc]

theorem vector_no_rule {W : Sq X} {o : X} (diff : DistinctRows W o)
    (start : ∃ i, i≠o ∧ W o i≠0) {A : X → Sq J} {n : ℕ} (free : Free A (n+1)) :
    ¬∃ c : List X → ℝ, ∀ b : X×J → ℝ,
      observed (transfer W A) o b (n+1) =
        ∑ d ∈ range (n+1), poly A c (d+1) *ᵥ observed (transfer W A) o b (n-d) := by
  rintro ⟨c,p⟩
  apply no_rule diff start n free
  refine ⟨c,fun B => ?_⟩
  ext i k
  have e := congrFun (p (fun a => B a.1 a.2 k)) i
  simp only [Finset.sum_apply,Matrix.mulVec,Matrix.dotProduct,column] at e
  simpa only [Matrix.sum_apply,Matrix.mul_apply] using e

theorem physical_no_rule {t : ℝ} (ht : 0<t) (lt : t<1) (size : 1<Fintype.card I)
    {A : Config I → Sq J} {n : ℕ} (free : Free A (n+1)) :
    ¬∃ c : List (Config I) → ℝ, ∀ b : Config I × J → ℝ,
      observed (transfer (V t) A) plus b (n+1) =
        ∑ d ∈ range (n+1), poly A c (d+1) *ᵥ observed (transfer (V t) A) plus b (n-d) :=
  vector_no_rule (different ht lt size) (initial ht lt size) free

#print axioms column
#print axioms vector_no_rule
#print axioms physical_no_rule
end Channel154

