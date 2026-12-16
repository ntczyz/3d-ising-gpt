import Dynamics190

/-! One distinguished site carries a discrete derivative. Transition
coefficients are nonnegative in the attractive regime, even when the
Walsh-history expansion of the same difference is unstable. -/
namespace Tag190
open Order190 Dynamics190 Flip190 Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]
local notation "Ω" => V → Bool
local notation "𝓕" => (V → Bool) → ℝ
local notation "𝓓" => V → (V → Bool) → ℝ

def grad (f : 𝓕) (v : V) (σ : Ω) :=
  f (Function.update σ v true) - f (Function.update σ v false)

def reset (p : 𝓓) (i : V) (f : 𝓕) (σ : Ω) :=
  mix (p i σ) (f (Function.update σ i false)) (f (Function.update σ i true))

def pass (p : 𝓓) (i : V) (F : 𝓓) (v : V) (σ : Ω) :=
  let b := p i (Function.update σ v true)
  let a := p i (Function.update σ v false)
  if i = v then (b-a)*F v σ
  else (1-b)*F v (Function.update σ i false) + b*F v (Function.update σ i true)
       + (b-a)*F i (Function.update σ v false)

theorem interchange (p : 𝓓) (i : V) (f : 𝓕) :
    grad (reset p i f) = pass p i (grad f) := by
  funext v σ
  by_cases h : i = v
  · subst i
    simp only [pass,grad,reset,mix,if_true,Function.update_idem]
    ring
  simp only [pass,grad,reset,mix,if_neg h]
  simp only [Function.update_comm h]
  ring

def regular (p : 𝓓) :=
  (∀ i σ, 0≤p i σ ∧ p i σ≤1) ∧ (∀ i, rising (p i)) ∧
  ∀ i σ, p i (reverseSpin σ) = 1-p i σ

variable {p : V → (V → Bool) → ℝ}

theorem weights (hp : regular p) (i v : V) (σ : Ω) :
    0 ≤ p i (Function.update σ v true) ∧
    0 ≤ 1-p i (Function.update σ v true) ∧
    0 ≤ p i (Function.update σ v true)-p i (Function.update σ v false) := by
  exact ⟨(hp.1 i _).1,sub_nonneg.mpr (hp.1 i _).2,
    sub_nonneg.mpr (hp.2.1 i (change (fun _ x => x : below σ σ) v (fun _ => rfl : false=true → true=true)))⟩

theorem pass_positive (hp : regular p) (i : V) {F : 𝓓} (h : ∀ i σ, 0≤F i σ) :
    ∀ v σ, 0 ≤ pass p i F v σ := by
  intro v σ
  obtain ⟨a,b,c⟩ := weights hp i v σ
  unfold pass
  dsimp only
  split
  · exact mul_nonneg c (h _ _)
  · exact add_nonneg (add_nonneg (mul_nonneg b (h _ _)) (mul_nonneg a (h _ _)))
      (mul_nonneg c (h _ _))

theorem exact_modulus (A : Finset V) (v : V) (σ : Ω) :
    |grad (parity A) v σ|=grad (field A) v σ := by
  induction A using Finset.induction_on with
  | empty => simp [grad,parity,field]
  | @insert a A ha ih =>
    by_cases e : a=v
    · subst a
      have d (b : Bool) : parity A (Function.update σ v b)=parity A σ := by
        unfold parity
        apply prod_congr rfl
        intro i hi
        rw [Function.update_noteq (show i≠v by intro t; subst i; contradiction)]
      have f (b : Bool) : field A (Function.update σ v b)=field A σ := by
        unfold field
        apply sum_congr rfl
        intro i hi
        rw [Function.update_noteq (show i≠v by intro t; subst i; contradiction)]
      simp only [grad,parity,field,prod_insert ha,sum_insert ha,Function.update_same]
      rw [←parity,←parity,←field,←field,d,d,f,f]
      have h : spin true*parity A σ-spin false*parity A σ=2*parity A σ := by
        norm_num [spin]; ring
      rw [h,abs_mul,signs]
      norm_num [spin]
    · simp only [grad,parity,field,prod_insert ha,sum_insert ha,Function.update_noteq e]
      rw [←mul_sub,abs_mul,add_sub_add_left_eq_sub]
      have s : |spin (σ a)|=1 := by cases σ a <;> norm_num [spin]
      rw [s,one_mul]
      exact ih

#print axioms interchange
#print axioms weights
#print axioms pass_positive
#print axioms exact_modulus
end
end Tag190
