import Corner155Defect
import Corner155History
open Finset Mirror150 Channel154 Tile148
open scoped Matrix BigOperators
noncomputable section
namespace Corner155
variable {X J I : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]
variable {W : Sq X} {A : X → Sq J} {S : Finset X} {h : X → J → ℝ} {n : ℕ}

theorem no_rule (ok : CanEscape W S) (hit : ∃ j,active W S j)
    (pos : ∀ i j,0<W i j) (free : LastFree A h n) (o : X) (c : X → List X → ℝ) :
    observed (transfer W A) o (Function.uncurry h) (n+1) ≠
      ∑ s ∈ S,∑ d ∈ range n,poly A (c s) (d+1) *ᵥ
        observed (transfer W A) s (Function.uncurry h) (n-d) := by
  intro eq
  obtain ⟨j,hj⟩ := hit
  obtain ⟨w,k⟩ := survives ok n (W o) c j hj (pos _ _).ne'
  let B : X → Sq J := fun i => Matrix.diagonal (h i)
  have b (i : X) : B i *ᵥ (fun _ => (1:ℝ)) = h i := by
    funext x
    simp [B,Matrix.mulVec,Matrix.dotProduct,Matrix.diagonal_apply]
  have e : gap W A B S n (W o) c *ᵥ (fun _ => (1:ℝ)) = 0 := by
    rw [gap,sub_action,sum_action]
    have f : train W A B n (W o) = walk W A B (n+1) o := rfl
    rw [f,walk_action]
    simp only [try_action,b]
    exact sub_eq_zero.mpr eq
  rw [expand_gap,sum_action] at e
  simp only [scale_action,←Matrix.mulVec_mulVec,b] at e
  exact k (free _ e w)

theorem state_pow {M : Sq (X×J)} {β : ℝ} (eq : M *ᵥ Function.uncurry h =
    β • Function.uncurry h) (k : ℕ) (x : X) :
    observed M x (Function.uncurry h) k=β^k • h x := by
  have p : M^k *ᵥ Function.uncurry h = β^k • Function.uncurry h := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,←Matrix.mulVec_mulVec,eq,Matrix.mulVec_smul,ih,smul_smul,pow_succ']
  funext j
  rw [observed,p]
  rfl

theorem half_eigen {t β : ℝ} (ht : 0<t) (lt : t<1) {A : Config I → Sq J}
    {h : Config I → J → ℝ} (free : LastFree A h n)
    (eq : transfer (V t) A *ᵥ Function.uncurry h=β • Function.uncurry h)
    (S : Finset (Config I)) (o : Config I) (c : Config I → List (Config I) → ℝ)
    (rule : β^(n+1) • h o = ∑ s ∈ S,∑ d ∈ range n,
      poly A (c s) (d+1) *ᵥ (β^(n-d) • h s)) :
    2^Fintype.card I ≤ 2*S.card := by
  by_contra! e
  have small : 2*S.card < Fintype.card (Config I) := by
    simpa only [Config,Fintype.card_fun,Fintype.card_bool] using e
  apply no_rule (escape ht S) (some_active _ _ small) (Mirror150.vertical_pos _ ht lt)
    free o c
  simp only [state_pow eq,rule]

#print axioms no_rule
#print axioms state_pow
#print axioms half_eigen
end Corner155
