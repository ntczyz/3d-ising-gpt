import Flip190
import Mathlib.Tactic.Positivity

/-! Attractiveness for one actual polynomial single-site update
and an arbitrary ordered sweep. -/
namespace Order190
open Flip190 Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]
local notation "Ω" => V → Bool
def below (σ τ : Ω) := ∀ i, σ i=true → τ i=true
def rising (f : (Ω) → ℝ) := ∀ ⦃σ τ⦄, below σ τ → f σ ≤ f τ
def up (q : ℝ) (s : Finset V) (v : V) (σ : Ω) :=
  if σ v then 1 - rate q s v σ else rate q s v σ

variable {q : ℝ}
theorem bounds (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset V) (v : V) (σ : Ω) :
    0 ≤ rate q s v σ ∧ rate q s v σ ≤ 1/2 := by
  rw [polynomial]
  exact ⟨by positivity,div_le_div_of_nonneg_right (by simpa only [pow_zero] using pow_le_pow_of_le_one hq hq' (Nat.zero_le (s.filter (fun y => σ v=σ y)).card)) (by norm_num)⟩

theorem prob (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset V) (v : V) (σ : Ω) :
    0 ≤ up q s v σ ∧ up q s v σ ≤ 1 := by
  obtain ⟨a,b⟩ := bounds hq hq' s v σ
  unfold up
  split <;> constructor <;> linarith

theorem attractive (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset V) (v : V) :
    rising (up q s v) := by
  intro σ τ h
  have hσ := bounds hq hq' s v σ
  have hτ := bounds hq hq' s v τ
  unfold up
  split
  · rename_i a
    rw [if_pos (h v a)]
    apply sub_le_sub_left
    rw [polynomial,polynomial]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply pow_le_pow_of_le_one hq hq'
    apply card_le_card
    intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,(h v a).trans (h i (e.symm.trans a)).symm⟩
  · rename_i a
    split
    · linarith [hσ.2,hτ.2]
    · rename_i b
      rw [polynomial,polynomial]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply pow_le_pow_of_le_one hq hq'
      apply card_le_card
      intro i hi
      obtain ⟨m,e⟩ := mem_filter.mp hi
      have r : σ i ≠ true := fun w => b (e.trans (h i w))
      exact mem_filter.mpr ⟨m,by cases x : σ v <;> cases y : σ i <;> simp_all⟩

def mix (p a b : ℝ) := (1-p)*a+p*b
theorem mix_order {a b c d p r : ℝ} (lo : a≤c) (hi : b≤d)
    (cd : c≤d) (hp : 0≤p) (hp' : p≤1) (hpr : p≤r) :
    mix p a b ≤ mix r c d := by
  calc
    _ ≤ mix p c d := add_le_add
      (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left hi hp)
    _ ≤ _ := by unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr cd)]

theorem conserve (q : ℝ) (s : Finset V) (v : V) (f : (Ω) → ℝ) (σ : Ω) :
    step q s v f σ = mix (up q s v σ) (f (Function.update σ v false))
      (f (Function.update σ v true)) := by
  have m : Function.update σ v (σ v)=σ := by simp
  unfold step up toggle mix
  cases h : σ v
  · rw [h] at m
    simp [m]
  · rw [h] at m
    simp [m]
    ring

theorem change {σ τ : Ω} (h : below σ τ) (v : V) {b c : Bool}
    (e : b=true → c=true) : below (Function.update σ v b) (Function.update τ v c) := by
  intro i
  by_cases a : i=v
  · subst i
    simpa using e
  · simpa [a] using h i

theorem preserves (hq : 0≤q) (hq' : q≤1) (s : Finset V) (v : V)
    {f : (Ω) → ℝ} (inc : rising f) : rising (step q s v f) := by
  intro σ τ h
  rw [conserve,conserve]
  have m := prob hq hq' s v σ
  exact mix_order (inc (change h v (fun x => x))) (inc (change h v (fun x => x)))
    (inc (change (fun _ x => x : below τ τ) v (fun _ => rfl)))
    m.1 m.2 (attractive hq hq' s v h)

def sweep (q : ℝ) (N : V → Finset V) : List V → ((Ω) → ℝ) → (Ω) → ℝ
  | [],f => f
  | v::vs,f => step q (N v) v (sweep q N vs f)

theorem update (hq : 0≤q) (hq' : q≤1) (N : V → Finset V) (vs : List V)
    {f : (Ω) → ℝ} (inc : rising f) : rising (sweep q N vs f) := by
  induction vs with
  | nil => exact inc
  | cons v vs ih => exact preserves hq hq' (N v) v ih

theorem max_start (hq : 0≤q) (hq' : q≤1) (N : V → Finset V) (vs : List V)
    {f : (Ω) → ℝ} (inc : rising f) :
    sweep q N vs f (fun _ => true) ≤ f (fun _ => true) := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih =>
    let x : V → Bool := fun _ => true
    have p := (bounds hq hq' (N v) v x).1
    have u : sweep q N vs f (toggle v x) ≤ sweep q N vs f x :=
      update hq hq' N vs inc (fun _ _ => rfl)
    change (1-rate q (N v) v x)*sweep q N vs f x +
        rate q (N v) v x*sweep q N vs f (toggle v x) ≤ f x
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left u p] :
      (1-rate q (N v) v x)*sweep q N vs f x + rate q (N v) v x*
       sweep q N vs f (toggle v x) ≤ sweep q N vs f x) ih

#print axioms bounds
#print axioms prob
#print axioms attractive
#print axioms mix_order
#print axioms conserve
#print axioms preserves
#print axioms update
#print axioms max_start
end
end Order190
