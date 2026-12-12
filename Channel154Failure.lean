import Channel154Multi
open Mirror150 Finset Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {X J I : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I]
variable {W : Sq X} {A : X → Sq J} {S : Finset X} {t : ℝ}

theorem sum_action {Y : Type*} (s : Finset Y) (F : Y → Sq J) (v : J → ℝ) :
    (∑ j ∈ s,F j) *ᵥ v = ∑ j ∈ s,F j *ᵥ v := by
  funext i
  simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.sum_apply,Finset.sum_apply,sum_mul]
  rw [sum_comm]

theorem scale_action (a : ℝ) (F : Sq J) (v : J → ℝ) :
    (a • F) *ᵥ v = a • (F *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,
    mul_assoc,←mul_sum]

theorem sub_action (F G : Sq J) (v : J → ℝ) :
    (F-G) *ᵥ v = F *ᵥ v - G *ᵥ v := by
  funext i
  simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.sub_apply,Pi.sub_apply,
    sub_mul,sum_sub_distrib]

theorem uniform_walk (W : Sq X) (A : X → Sq J) (v : J → ℝ) (n : ℕ) (o : X) :
    walk W A (fun _ => 1) n o *ᵥ v =
      observed (transfer W A) o (fun p => v p.2) n := by
  induction n generalizing o with
  | zero => funext i; simp [observed,walk]
  | succ n ih =>
    rw [walk,sum_action]
    simp only [scale_action,←Matrix.mulVec_mulVec,ih]
    funext i
    rw [observed,pow_succ',←Matrix.mulVec_mulVec]
    let h := fun p : X×J => v p.2
    change _ = ∑ a, transfer W A (o,i) a * (transfer W A^n *ᵥ h) a
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,transfer,
      Matrix.mulVec,Matrix.dotProduct,mul_assoc,mul_sum,observed,h]

theorem trial_action (W : Sq X) (A : X → Sq J) (n : ℕ) (s : X) (v : J → ℝ)
    (c : List X → ℝ) :
    trial W A s c (delayed W A (fun _ => 1)) n *ᵥ v =
      ∑ d ∈ range n, poly A c (d+1) *ᵥ observed (transfer W A) s (fun p => v p.2) (n-d) := by
  rw [trial,sum_action]
  apply sum_congr rfl
  intro d hd
  have k := mem_range.mp hd
  rw [one_later,show n-1-d+1=n-d by omega,←Matrix.mulVec_mulVec,uniform_walk]

theorem hidden_failure (ok : CanEscape W S) (nonempty : ∃ j,active W S j)
    (pos : ∀ i j,0<W i j) {v : J → ℝ} {n : ℕ} (free : VectorFree A v (n+1))
    (o : X) :
    ¬∃ c : X → List X → ℝ, observed (transfer W A) o (fun p => v p.2) (n+1) =
      ∑ s ∈ S,∑ d ∈ range n,poly A (c s) (d+1) *ᵥ
        observed (transfer W A) s (fun p => v p.2) (n-d) := by
  rintro ⟨c,h⟩
  obtain ⟨j,hj⟩ := nonempty
  obtain ⟨w,k⟩ := survives ok n (W o) c j hj (pos _ _).ne'
  have e : defect W A S n (W o) c *ᵥ v = 0 := by
    rw [defect,sub_action,sum_action]
    have f : train W A (fun _ => 1) n (W o) = walk W A (fun _ => 1) (n+1) o := rfl
    rw [f,uniform_walk,h]
    simp only [trial_action,sub_self]
  rw [expanded_multi,sum_action] at e
  simp only [scale_action] at e
  exact k (free _ e w)

theorem multi_failure {S : Finset (Config I)}
    (small : 2*S.card < Fintype.card (Config I)) {A : Config I → Sq J}
    {v : J → ℝ} {n : ℕ} (free : VectorFree A v (n+1)) (o : Config I)
    (ht : 0<t) (lt : t<1) :
    ¬∃ c : Config I → List (Config I) → ℝ,
      observed (transfer (V t) A) o (fun p => v p.2) (n+1) =
      ∑ s ∈ S,∑ d ∈ range n,poly A (c s) (d+1) *ᵥ
        observed (transfer (V t) A) s (fun p => v p.2) (n-d) :=
  hidden_failure (escape ht S) (some_active _ _ small) (vertical_pos _ ht lt) free o

#print axioms uniform_walk
#print axioms trial_action
#print axioms hidden_failure
#print axioms multi_failure
end Channel154

