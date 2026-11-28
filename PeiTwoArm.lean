import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PeiTwoArm
open scoped BigOperators
open Relation

-- Section 3: elimination of the independent attachment-event probability.
theorem attachment_identity (p a openings incidences H : ℝ) (hp : 0<p)
    (opened : openings=p*a)
    (closed : incidences-openings=(1-p)*a+H) :
    H=(p*incidences-openings)/p := by
  rw [eq_div_iff hp.ne']
  nlinarith [congrArg (fun z : ℝ => p*z) closed]

-- Section 5: augment the undirected open-bond relation by one edge.
def extra {V : Type*} (old : V → V → Prop) (s t x y : V) :=
  old x y ∨ (x=s ∧ y=t) ∨ (x=t ∧ y=s)

private theorem transferPath {V : Type*} (old : V → V → Prop) (s t : V)
    {x y : V} (h : ReflTransGen old x y) :
    ReflTransGen (extra old s t) x y := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (Or.inl e)

private theorem stay {V : Type*} {openEdge : V → V → Prop} (A : V → Prop)
    (closed : ∀ {x y}, A x → openEdge x y → A y)
    {x y : V} (hx : A x) (walk : ReflTransGen openEdge x y) : A y := by
  induction walk with
  | refl => exact hx
  | tail _ e ih => exact closed ih e

/-- Opening s--t joins the second path to the boundary while preserving
the separation at u--z. Instantiate A with the old cluster of u. -/
theorem opening_gives_two_arms {V : Type*} (old : V → V → Prop)
    (A boundary : V → Prop) (u z s t a b : V)
    (stable : ∀ {x y}, A x → old x y → A y)
    (au : A u) (nz : ¬ A z) (ns : ¬ A s) (nt : ¬ A t)
    (ua : ReflTransGen old u a) (ba : boundary a)
    (zs : ReflTransGen old z s) (tb : ReflTransGen old t b) (bb : boundary b) :
    let new := extra old s t
    (∃ k, boundary k ∧ ReflTransGen new u k) ∧
    (∃ k, boundary k ∧ ReflTransGen new z k) ∧ ¬ ReflTransGen new u z := by
  dsimp only
  have stable' : ∀ {x y}, A x → extra old s t x y → A y := by
    intro x y hx h
    rcases h with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact stable hx e
    · exact False.elim (ns hx)
    · exact False.elim (nt hx)
  exact ⟨⟨a, ba, transferPath old s t ua⟩,
         ⟨b, bb, ((transferPath old s t zs).tail (Or.inr (Or.inl ⟨rfl,rfl⟩))).trans
                  (transferPath old s t tb)⟩, fun h => nz (stay A stable' au h)⟩

/-- Fixed-edge surgery is injective when the edge was closed on its domain. -/
theorem setOpen_inj {E : Type*} [DecidableEq E] (edge : E) (x y : E → Bool)
    (hx : x edge = false) (hy : y edge = false)
    (eq : Function.update x edge true = Function.update y edge true) : x = y := by
  funext e
  by_cases he : e = edge
  · subst e; rw [hx,hy]
  · simpa [Function.update, he] using congrFun eq e

/-- The probability comparison uses one injection per fixed quadruple;
no global injectivity across different quadruples is assumed. -/
theorem surgery_mass {Ω : Type*} [DecidableEq Ω] (E T : Finset Ω)
    (openOne : Ω → Ω) (weight : Ω → ℝ) (k : ℝ) (hk : 0≤k)
    (wpos : ∀ x, 0 ≤ weight x)
    (inj : Set.InjOn openOne (E : Set Ω)) (lands : ∀ x ∈ E, openOne x ∈ T)
    (ratio : ∀ x ∈ E, weight x ≤ k*weight (openOne x)) :
    ∑ x ∈ E, weight x ≤ k * ∑ y ∈ T, weight y := by
  have hs : E.image openOne ⊆ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact lands x hx
  calc _ ≤ ∑ x ∈ E, k*weight (openOne x) := Finset.sum_le_sum ratio
       _ = k*∑ x ∈ E.image openOne, weight x := by
         rw [Finset.sum_image inj,Finset.mul_sum]
       _ ≤ _ := mul_le_mul_of_nonneg_left
         (Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => wpos x)) hk

-- Finite-energy factor from the FK configuration weights. Opening
-- changes the number of components by exactly zero or minus one.
theorem fk_open_ratio (p rest : ℝ) (hp : 0<p) (hp' : p≤1)
    (hr : 0≤rest) (k : ℕ) (merge : Bool) :
    (1-p)*rest * (2:ℝ)^(k + (if merge then 1 else 0)) ≤
      (2*(1-p)/p)*(p*rest*2^k) := by
  have eq : (2*(1-p)/p)*(p*rest*2^k) = 2*((1-p)*rest*2^k) := by
    field_simp [hp.ne']; ring
  rw [eq]
  cases merge
  · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp') hr) (pow_nonneg (by norm_num : (0:ℝ)≤2) k)]
  · simp [pow_succ]; ring_nf; exact le_rfl

theorem far_pair_union (far direct separated rho a n q M : ℝ)
    (hr : 0<rho) (parts : far = direct + separated)
    (touch : direct ≤ n*M) (gap : rho*separated ≤ a*q*M) :
    far ≤ (n + a*q/rho)*M := by
  have h : separated ≤ a*q*M/rho := (le_div_iff hr).mpr (by linarith)
  rw [parts]
  calc direct + separated ≤ n*M + a*q*M/rho := add_le_add touch h
       _ = _ := by ring

-- After the two Simon--Lieb cuts, an average over ordered cut-edge
-- pairs forces one lower bound in the unconditioned complement graph.
theorem complement_witness {A B : Type*} (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (corr : A → B → ℝ) (base beta : ℝ)
    (hp : 0 < beta)
    (cuts : base ≤ beta^2 * ∑ i ∈ as, ∑ j ∈ bs, corr i j) :
    ∃ i ∈ as, ∃ j ∈ bs,
      base/(beta^2 * (as.card:ℝ) * (bs.card:ℝ)) ≤ corr i j := by
  let t := base/(beta^2 * (as.card:ℝ) * (bs.card:ℝ))
  have ca : 0 < (as.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  have cb : 0 < (bs.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hb
  change ∃ i ∈ as, ∃ j ∈ bs, t ≤ corr i j
  by_contra! failed
  have avg : (∑ i ∈ as, ∑ j ∈ bs, corr i j) < ∑ _i ∈ as, ∑ _j ∈ bs, t := by
    apply Finset.sum_lt_sum_of_nonempty ha
    intro i hi
    exact Finset.sum_lt_sum_of_nonempty hb (fun j hj => failed i hi j hj)
  have h := lt_of_le_of_lt cuts (mul_lt_mul_of_pos_left avg (sq_pos_of_pos hp))
  have eq : beta^2*(∑ _i ∈ as, ∑ _j ∈ bs, t) = base := by
    simp [t, nsmul_eq_mul]
    field_simp [hp.ne',ca.ne',cb.ne']
    ring
  exact (lt_irrefl base) (eq ▸ h)

#print axioms complement_witness
#print axioms opening_gives_two_arms
#print axioms surgery_mass
#print axioms fk_open_ratio
#print axioms far_pair_union
end PeiTwoArm


