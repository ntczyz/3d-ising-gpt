import Bridge152Law
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151 Fold151Rank Restart151 Bridge151
noncomputable section
namespace Bridge152
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J]

def witness (G : Graph S J) (C : Finset S) (p : Config S → ℝ) (x : Config S) :=
  if p x < after G C p x then (-1:ℝ) else 1

theorem witness_norm (G : Graph S J) (C : Finset S) (p : Config S → ℝ) (x : Config S) :
    |witness G C p x| ≤ 1 := by unfold witness; split <;> norm_num

theorem dual (G : Graph S J) (C : Finset S) (p : Config S → ℝ) :
    ∑ x, p x * (witness G C p x - localMean G C (witness G C p) x) =
    ∑ x, |p x - after G C p x| := by
  simp only [mul_sub,sum_sub_distrib]
  rw [←after_action,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [←sub_mul,witness]
  split
  · rename_i h
    rw [abs_of_neg (sub_neg.mpr h)]
    ring
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h)),mul_one]

theorem after_nn (G : Graph S J) (C : Finset S) (p : Config S → ℝ)
    (nn : ∀ x, 0≤p x) (y : Config S) : 0≤after G C p y :=
  sum_nonneg (fun x _ => mul_nonneg (nn x) (update_nonneg _ _ _ _))

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Density (I : Type*) := ∀ m, Fin (m+1) → States m I → ℝ

def prior (M : Mat I) (z : ℝ) (R k : ℕ) (l : List I) : Density I :=
  fun m _ => prob M z R k l m

def posterior (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (b : ℕ) (A : Finset I) (p : Density I) : Density I :=
  fun m s => after (torus t q ht lt hq E m) (band b s A) (p m s)

def variation (N : ℕ) (p r : Density I) :=
  (∑ m ∈ range N, ∑ s, ∑ x, |p m s x - r m s x|)/2

def IsProbability (N : ℕ) (p : Density I) :=
  (∀ m s x, 0≤p m s x) ∧ (∑ m ∈ range N, ∑ s, ∑ x, p m s x)=1

theorem prob_prior {M : Mat I} {z : ℝ} {R : ℕ} {l : List I}
    (nn : Positive M) (root : IsRoot M l R z) (k : ℕ) :
    IsProbability (limit R k l) (prior M z R k l) :=
  ⟨fun m _ => prob_nonneg nn root k m,normalized nn root k⟩

theorem prob_posterior (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (b : ℕ) (A : Finset I) {p : Density I} {N : ℕ}
    (h : IsProbability N p) :
    IsProbability N (posterior t q ht lt hq E b A p) := by
  refine ⟨fun m s => after_nn _ _ _ (h.1 m s),?_⟩
  simp only [posterior,after_mass,h.2]

theorem tv {t q z : ℝ} (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w)
    (n : ℕ) (root : IsRoot (T t q E) (u++w) (n+2) z)
    (k b : ℕ) (A : Finset I) (sub : A ⊆ w.toFinset) :
    let B := budget (factor q D) (loss (q^(D+2)) (n+1))
    let p := prior (T t q E) z (n+2) k (u++w)
    variation (limit (n+2) k (u++w)) p (posterior t q ht lt (zero_lt_one.trans_le hq) E b A p)
      ≤ b * B * (1-1/B)^u.length := by
  intro B p
  let G := torus t q ht lt (zero_lt_one.trans_le hq) E
  let f : Test I := fun m s => witness (G m) (band b s A) (p m s)
  have h := prefix_error ht lt hq hc E D hd u w nd all n root k b A sub f
    (fun _ _ _ => witness_norm _ _ _ _)
  let diff : Test I := fun m s => defect (G m) b A s (f m s)
  change |average _ _ _ _ _ (pooled diff)| ≤ 2*b*B*(1-1/B)^u.length at h
  rw [expectation] at h
  have key (m : ℕ) (s : Fin (m+1)) :
      (∑ x, prob (T t q E) z (n+2) k (u++w) m x * diff m s x) =
      ∑ x, |p m s x - posterior t q ht lt (zero_lt_one.trans_le hq) E b A p m s x| :=
    dual (G m) (band b s A) (p m s)
  simp only [key] at h
  rw [variation,div_le_iff (by norm_num : (0:ℝ)<2)]
  exact ((le_abs_self _).trans h).trans_eq (by ring)

#print axioms dual
#print axioms prob_prior
#print axioms prob_posterior
#print axioms tv
end Bridge152
