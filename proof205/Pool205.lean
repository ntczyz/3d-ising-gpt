import Budget205

namespace Stack205
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {m k : ℕ} {c C : ℝ} {A J T : Type*}

/-- Sum over the labelled geometric data, keeping every planar shape.
    The input on each pool is the planar one-droplet estimate. -/
theorem plane_product (pool : ℕ → Finset A) (W : A → ℝ)
    (w0 : ∀ a, 0 ≤ W a)
    (plane : ∀ s ≥ 2, (∑ p ∈ pool s, W p) ≤ C*exp (c*(s:ℝ)^2))
    (b : Fin (k+1) → ℕ) (hm : ∑ i, b i = m) (h : ∀ i, 2 ≤ b i)
    (hc : 0 ≤ c) (hC : 0 ≤ C) :
    (∏ i, (∑ p ∈ pool (b i), W p)) ≤
      C*exp (c*(m:ℝ)^2)*(C*exp (-2*c*m))^k := by
  have P := prod_le_prod (s := univ) (fun i _ => sum_nonneg
    (s := pool (b i)) (fun p _ => w0 p)) (fun i _ => plane _ (h i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at P
  refine P.trans ((mul_le_mul_of_nonneg_left (stacked_weight b hm h hc)
    (pow_nonneg hC _)).trans_eq ?_)
  rw [pow_succ,mul_pow]
  ring

abbrev Choice (k : ℕ) (A : Type*) := (i : Fin (k+1)) → i ∈ (univ : Finset (Fin (k+1))) → A

def poolProduct (W : A → ℝ) (p : Choice k A) :=
  ∏ i ∈ (univ : Finset (Fin (k+1))).attach, W (p i.val i.property)

lemma one_label (pool : ℕ → Finset A) (W : A → ℝ) (s : Finset T)
    (code : T → Choice k A) (inj : Set.InjOn code s)
    (b : Fin (k+1) → ℕ) (ok : ∀ t ∈ s, ∀ i hi, code t i hi ∈ pool (b i))
    (charge : T → ℝ) (le : ∀ t ∈ s, charge t ≤ poolProduct W (code t))
    (w0 : ∀ a, 0 ≤ W a) :
    (∑ t ∈ s, charge t) ≤ ∏ i, (∑ p ∈ pool (b i), W p) := by
  let u := (univ : Finset (Fin (k+1)))
  have sub : s.image code ⊆ u.pi (fun i => pool (b i)) := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact mem_pi.mpr (ok t ht)
  rw [Finset.prod_sum univ (fun i => pool (b i)) (fun _ p => W p)]
  change _ ≤ ∑ p ∈ u.pi (fun i => pool (b i)), poolProduct W p
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => prod_nonneg (fun _ _ => w0 _)))
  rw [sum_image inj]
  exact sum_le_sum le

/-- The finite labels include plane budgets, positions and membership
    in ordered factors of log. Only tuples compatible with a given label
    are admitted and they need not exhaust its Cartesian product. -/
theorem all_labels (pool : ℕ → Finset A) (W : A → ℝ)
    (w0 : ∀ a, 0 ≤ W a)
    (plane : ∀ s ≥ 2, (∑ p ∈ pool s, W p) ≤ C*exp (c*(s:ℝ)^2))
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (labels : Finset J) (nlab : labels.card ≤ (54*m^9)^k)
    (s : J → Finset T) (b : J → Fin (k+1) → ℕ)
    (hm : ∀ j ∈ labels, ∑ i, b j i = m)
    (h : ∀ j ∈ labels, ∀ i, 2 ≤ b j i)
    (code : J → T → Choice k A) (inj : ∀ j ∈ labels, Set.InjOn (code j) (s j))
    (ok : ∀ j ∈ labels, ∀ t ∈ s j, ∀ i hi, code j t i hi ∈ pool (b j i))
    (charge : T → ℝ)
    (le : ∀ j ∈ labels, ∀ t ∈ s j, charge t ≤ poolProduct W (code j t)) :
    (∑ j ∈ labels, ∑ t ∈ s j, charge t) ≤
      C*exp (c*(m:ℝ)^2)*(ratio c C m)^k := by
  have est (j) (hj : j ∈ labels) := (one_label pool W (s j) (code j) (inj j hj)
    (b j) (ok j hj) charge (le j hj) w0).trans
    (plane_product pool W w0 plane (b j) (hm j hj) (h j hj) hc hC)
  refine (sum_le_sum est).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have nc : (labels.card:ℝ) ≤ (54*(m:ℝ)^9)^k := by exact_mod_cast nlab
  refine (mul_le_mul_of_nonneg_right nc (by positivity)).trans_eq ?_
  unfold ratio
  rw [show 54*C*(m:ℝ)^9*exp (-2*c*m) = (54*(m:ℝ)^9)*(C*exp (-2*c*m)) by ring,
    mul_pow (54*(m:ℝ)^9) (C*exp (-2*c*m))]
  ring

#print axioms plane_product
#print axioms one_label
#print axioms all_labels
end
end Stack205
