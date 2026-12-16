import Order190

/-! A dimension-dependent polynomial acceleration preserving attractiveness.
No differentiability or external physical input enters these identities. -/
namespace Fast190
open Flip190 Order190 Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]
local notation "Ω" => V → Bool

def gain (x : ℝ) := (3-x)/4
def jump (q : ℝ) (S : Finset V) (v : V) (σ : Ω) :=
  gain (q^S.card) * q^(S.filter fun y => σ v=σ y).card
def put (q : ℝ) (S : Finset V) (v : V) (σ : Ω) :=
  if σ v then 1-jump q S v σ else jump q S v σ
def act (q : ℝ) (S : Finset V) (v : V) (f : (Ω) → ℝ) (σ : Ω) :=
  (1-jump q S v σ)*f σ+jump q S v σ*f (toggle v σ)

variable {q : ℝ}
theorem bounds (hq : 0 ≤ q) (hq' : q ≤ 1) (m : ℕ) :
    0 ≤ q^m ∧ q^m ≤ 1 := by
  exact ⟨by positivity, by simpa using pow_le_pow_of_le_one hq hq' (Nat.zero_le m)⟩

theorem jump_bounds (hq : 0 ≤ q) (hq' : q ≤ 1) (S : Finset V) (v : V) (σ : Ω) :
    q^S.card/2 ≤ jump q S v σ ∧ jump q S v σ ≤ 3/4 := by
  have a := bounds hq hq' S.card
  have b := bounds hq hq' (S.filter fun y => σ v=σ y).card
  have c := pow_le_pow_of_le_one hq hq' (card_filter_le S (fun y => σ v=σ y))
  unfold jump gain
  constructor <;> nlinarith [a.1,a.2,b.1,b.2]

theorem scale (q : ℝ) (S : Finset V) (v : V) (σ : Ω) :
    jump q S v σ=2*gain (q^S.card)*rate q S v σ := by
  rw [polynomial,jump]
  ring

theorem cross {a b d : ℕ} (hq : 0 ≤ q) (hq' : q ≤ 1) (h : d ≤ a+b) :
    gain (q^d)*q^a+gain (q^d)*q^b ≤ 1 := by
  have r := (bounds hq hq' d).2
  have t := pow_le_pow_of_le_one hq hq' h
  rw [pow_add] at t
  have e : q^a+q^b ≤ 1+q^d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (bounds hq hq' a).2)
        (sub_nonneg.mpr (bounds hq hq' b).2)]
  have u : gain (q^d)*(1+q^d)=1-(1-q^d)^2/4 := by unfold gain; ring
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left e (show 0≤gain (q^d) by unfold gain; linarith)).trans
     (by rw [u]; nlinarith [sq_nonneg (1-q^d)])

theorem count {σ τ : Ω} (S : Finset V) (v : V) (h : below σ τ)
    (a : σ v≠true) (b : τ v=true) :
    S.card ≤ (S.filter fun y => σ v=σ y).card+(S.filter fun y => τ v=τ y).card := by
  let F := S.filter fun y => σ v=σ y
  let G := S.filter fun y => τ v=τ y
  have sub : S ⊆ F∪G := by
    intro i hi
    by_cases e : σ i=true
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,b.trans (h i e).symm⟩))
    · have same : σ v=σ i := by cases x : σ v <;> cases y : σ i <;> simp_all
      exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,same⟩))
  exact (card_le_card sub).trans (card_union_le F G)

theorem attractive (hq : 0 ≤ q) (hq' : q ≤ 1) (S : Finset V) (v : V) :
    rising (put q S v) := by
  intro σ τ h
  have u : up q S v σ≤up q S v τ := Order190.attractive hq hq' S v h
  have g : 0 ≤ 2*gain (q^S.card) := by unfold gain; linarith [(bounds hq hq' S.card).2]
  unfold up at u
  unfold put
  by_cases a : σ v=true
  · rw [if_pos a,if_pos (h v a)] at u ⊢
    rw [scale,scale]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) g) _
  rw [if_neg a] at u ⊢
  by_cases b : τ v=true
  · rw [if_pos b]
    exact le_sub_iff_add_le.mpr (cross hq hq' (count S v h a b))
  rw [if_neg b] at u ⊢
  rw [scale,scale]
  exact mul_le_mul_of_nonneg_left u g

theorem to_mix (q : ℝ) (S : Finset V) (v : V) (f : (Ω) → ℝ) (σ : Ω) :
    act q S v f σ=mix (put q S v σ) (f (Function.update σ v false))
        (f (Function.update σ v true)) := by
  have e : Function.update σ v (σ v)=σ := by simp
  unfold act put mix toggle
  cases h : σ v
  · rw [h] at e
    simp [e]
  · rw [h] at e
    simp [e]
    ring

theorem preserves (hq : 0≤q) (hq' : q≤1) (S : Finset V) (v : V)
    {f : (Ω) → ℝ} (inc : rising f) : rising (act q S v f) := by
  intro σ τ h
  rw [to_mix,to_mix]
  have b := jump_bounds hq hq' S v σ
  have m : 0≤put q S v σ ∧ put q S v σ≤1 := by
    unfold put
    have y := (bounds hq hq' S.card).1
    split <;> constructor <;> linarith [b.1,b.2]
  exact mix_order (inc (change h v (fun x => x))) (inc (change h v (fun x => x)))
    (inc (change (fun _ x => x : below τ τ) v (fun _ => rfl)))
    m.1 m.2 (attractive hq hq' S v h)

theorem balance (q : ℝ) (S : Finset V) (v : V) (σ : Ω) :
    weight q S v σ * jump q S v σ = q^S.card*gain (q^S.card) := by
  rw [scale,←mul_assoc,mul_comm (weight _ _ _ _),mul_assoc,local_balance]
  ring

theorem stationary [Fintype V] (q : ℝ) (S : Finset V) (v : V) (R f : (Ω) → ℝ)
    (rest : ∀ σ, R (toggle v σ)=R σ) :
    ∑ σ, R σ*weight q S v σ * act q S v f σ =
       ∑ σ, R σ*weight q S v σ*f σ := by
  let d := 2*gain (q^S.card)
  have eq (σ : Ω) : R σ*weight q S v σ*act q S v f σ =
      (1-d)*(R σ*weight q S v σ*f σ)+d*(R σ*weight q S v σ*step q S v f σ) := by
    rw [act,scale,step]
    dsimp only [d]
    ring
  simp only [eq,sum_add_distrib,←mul_sum,Flip190.stationary q S v R f rest]
  ring

#print axioms jump_bounds
#print axioms cross
#print axioms count
#print axioms attractive
#print axioms preserves
#print axioms balance
#print axioms stationary
end
end Fast190
