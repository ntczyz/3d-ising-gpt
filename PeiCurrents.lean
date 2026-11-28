import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Instances.ENNReal

/-! Finite-graph bookkeeping for the adjacent-edge current surgeries in
Pei, Lemmas 7.5 and 8.1. The unbounded occupation numbers range over ℕ.
External ghost edges may be included in the weight and the degree sums.
Physical reachability below uses only internal bonds; a ghost connection
ends at a vertex marked by a positive ghost bond. -/
namespace PeiCurrents
open scoped BigOperators ENNReal

variable {E V : Type*} [DecidableEq E]

def put (n : E → ℕ) (e : E) (k : ℕ) : E → ℕ :=
  fun f => if f = e then k else n f

theorem put_inj_on_closed (e : E) (k : ℕ) (n m : E → ℕ)
    (hn : n e = 0) (hm : m e = 0) (eq : put n e k = put m e k) : n = m := by
  funext f
  by_cases h : f = e
  · simp [h, hn, hm]
  · simpa [put, h] using congrFun eq f

noncomputable def weight (s : Finset E) (J : E → ℝ) (n : E → ℕ) : ℝ :=
  ∏ f ∈ s, J f ^ n f / (n f).factorial

theorem weight_put_closed (s : Finset E) (J : E → ℝ) (n : E → ℕ)
    (e : E) (he : e ∈ s) (hn : n e = 0) (k : ℕ) :
    weight s J (put n e k) = (J e ^ k / k.factorial) * weight s J n := by
  unfold weight
  rw [← Finset.mul_prod_erase s _ he, ← Finset.mul_prod_erase s
    (fun f => J f ^ n f / ((n f).factorial : ℝ)) he]
  simp only [put, if_pos rfl, hn, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro f hf
  simp [ (Finset.mem_erase.mp hf).1 ]

-- Apply to the incident bonds of each vertex, including boundary bonds.
theorem degree_put_closed (s : Finset E) (n : E → ℕ) (e : E) (hn : n e = 0)
    (k : ℕ) : (∑ f ∈ s, put n e k f) = (∑ f ∈ s, n f) + (if e ∈ s then k else 0) := by
  by_cases he : e ∈ s
  · rw [if_pos he, ← Finset.add_sum_erase s (put n e k) he,
      ← Finset.add_sum_erase s n he]
    simp only [put, if_pos rfl, hn, zero_add, if_true]
    rw [Nat.add_comm k]
    congr 1
    apply Finset.sum_congr rfl
    intro f hf
    simp [(Finset.mem_erase.mp hf).1]
  · rw [if_neg he, Nat.add_zero]
    apply Finset.sum_congr rfl
    intro f hf
    have h : f ≠ e := fun eq => he (eq ▸ hf)
    simp [put,h]

theorem put_two_preserves_parity (s : Finset E) (n : E → ℕ) (e : E) (hn : n e = 0) :
    (∑ f ∈ s, put n e 2 f) % 2 = (∑ f ∈ s, n f) % 2 := by
  rw [degree_put_closed s n e hn]
  split <;> omega

theorem put_one_toggles_incident (s : Finset E) (n : E → ℕ) (e : E)
    (he : e ∈ s) (hn : n e = 0) :
    (∑ f ∈ s, put n e 1 f) % 2 = 1 - (∑ f ∈ s, n f) % 2 := by
  rw [degree_put_closed s n e hn, if_pos he]
  omega

-- Integrate the injection on actual unbounded currents.  The factor W
-- carries all weights of the untouched current.  A and B may impose
-- arbitrary source and cluster constraints.  The two geometric inputs
-- are closedness on A and membership of the updated pair in B.
theorem surgery_mass {T : Type*} (s : Finset E) (J : E → ℝ)
    (e : E) (he : e ∈ s) (k : ℕ) (hj : 0 ≤ J e)
    (W : T → ℝ≥0∞) (A B : Set (T × (E → ℕ)))
    (closed : ∀ z ∈ A, z.2 e = 0)
    (image : ∀ z ∈ A, (z.1, put z.2 e k) ∈ B) :
    ENNReal.ofReal (J e ^ k / k.factorial) *
      (∑' z : A, W z.val.1 * ENNReal.ofReal (weight s J z.val.2)) ≤
      ∑' z : B, W z.val.1 * ENNReal.ofReal (weight s J z.val.2) := by
  let f : A → B := fun z => ⟨(z.val.1, put z.val.2 e k), image z.val z.property⟩
  have inj : Function.Injective f := by
    intro z z' eq
    apply Subtype.ext
    have pre := congrArg Subtype.val eq
    have h1 := congrArg Prod.fst pre
    have h2 := congrArg Prod.snd pre
    exact Prod.ext h1 (put_inj_on_closed e k _ _
      (closed _ z.property) (closed _ z'.property) h2)
  rw [← ENNReal.tsum_mul_left]
  refine (le_of_eq (tsum_congr ?_)).trans (ENNReal.tsum_comp_le_tsum_of_injective inj
    (fun z : B => W z.val.1 * ENNReal.ofReal (weight s J z.val.2)))
  intro z
  change _ = W z.val.1 * ENNReal.ofReal (weight s J (put z.val.2 e k))
  rw [weight_put_closed s J _ e he (closed _ z.property), ENNReal.ofReal_mul]
  · ac_rfl
  · exact div_nonneg (pow_nonneg hj _) (Nat.cast_nonneg _)

-- Internal edges and the ghost marks have different types of effect.
inductive Path (R : V → V → Prop) (x : V) : V → Prop
  | nil : Path R x x
  | snoc {u v} : Path R x u → R u v → Path R x v

def augmented (R : V → V → Prop) (b c : V) (x y : V) :=
  R x y ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = b)

theorem path_lift {R S : V → V → Prop} (h : ∀ x y, R x y → S x y)
    {x y : V} (p : Path R x y) : Path S x y := by
  induction p with
  | nil => exact .nil
  | snoc _ edge ih => exact .snoc ih (h _ _ edge)

-- Adding b--c off the component of x leaves that component unchanged.
theorem unchanged_component {R : V → V → Prop} {x b c y : V}
    (hb : ¬ Path R x b) (hc : ¬ Path R x c) :
    Path (augmented R b c) x y ↔ Path R x y := by
  constructor
  · intro p
    induction p with
    | nil => exact .nil
    | snoc _ edge ih =>
      rcases edge with edge | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .snoc ih edge
      · exact (hb ih).elim
      · exact (hc ih).elim
  · exact path_lift (fun _ _ h => Or.inl h)

def reachesMark (R : V → V → Prop) (mark : V → Prop) (x : V) :=
  ∃ w, Path R x w ∧ mark w

theorem keep_ghost_path {R : V → V → Prop} {mark : V → Prop} {x b c : V}
    (h : reachesMark R mark x) : reachesMark (augmented R b c) mark x := by
  obtain ⟨w,p,m⟩ := h
  exact ⟨w,path_lift (fun _ _ edge => Or.inl edge) p,m⟩

theorem path_join {R : V → V → Prop} {x y z : V}
    (p : Path R x y) (q : Path R y z) : Path R x z := by
  induction q with
  | nil => exact p
  | snoc _ edge ih => exact .snoc ih edge

-- u' is on the complement side, b=v' is the end of its old path, and
-- c=v lies on the previously marked cluster of y.
theorem newly_reaches_mark {R : V → V → Prop} {mark : V → Prop} {u b c : V}
    (p : Path R u b) (h : reachesMark R mark c) :
    reachesMark (augmented R b c) mark u := by
  obtain ⟨w,q,m⟩ := keep_ghost_path (b := b) (c := c) h
  have left : Path (augmented R b c) u b := path_lift (fun _ _ edge => Or.inl edge) p
  exact ⟨w,path_join (.snoc left (Or.inr (Or.inl ⟨rfl,rfl⟩))) q,m⟩

#print axioms weight_put_closed
#print axioms degree_put_closed
#print axioms put_inj_on_closed
#print axioms unchanged_component
#print axioms keep_ghost_path
#print axioms surgery_mass
#print axioms newly_reaches_mark
end PeiCurrents
