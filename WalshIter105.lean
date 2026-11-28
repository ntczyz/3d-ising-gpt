import WalshPast105
namespace WalshIter105
open BigOperators Finset ThermalSeries105 InfiniteStar105 AllSources105 ResumStar105
noncomputable section
attribute [local instance] Classical.propDecidable
def grp (s : A) (hs : live s) (k : ℕ) (f : A → ℝ) := ∑ H∈(active s hs).powersetCard k,f (child s H)
def op (u : ℝ) (f : A → ℝ) (s : A) := if hs : live s then
  (a1 u*grp s hs 1 f+a3 u*grp s hs 3 f+a5 u*grp s hs 5 f)/den u else 1
def approx (u : ℝ) : ℕ → A → ℝ
 | 0 => fun _ => 0
 | n+1 => op u (approx u n)

theorem denPos (u : ℝ) : 0<den u := by unfold den; positivity
theorem fixed (K : ℝ) (hk : 0≤K) (s : A) : C K s=op K.tanh (C K) s := by
  unfold op; split_ifs with hs
  · apply (eq_div_iff (denPos _).ne').mpr
    rw [mul_comm]; exact WalshPast105.update s _ (Classical.choose_spec hs) K hk
  · exact terminal s hs K hk
theorem grpBound (s : A) (hs : live s) (k : ℕ) (f g : A → ℝ) (b : ℝ)
    (δ : ∀ t,|f t-g t|≤b) : |grp s hs k f-grp s hs k g|≤(6.choose k:ℝ)*b := by
  unfold grp
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i∈(active s hs).powersetCard k,b := Finset.sum_le_sum (fun H _ => δ _)
    _ = _ := by simp [active,Finset.card_powersetCard,Degree103.star_card]
theorem lip (u : ℝ) (hu : 0≤u) (f g : A → ℝ) (b : ℝ) (hb : 0≤b)
    (δ : ∀ t,|f t-g t|≤b) (s : A) : |op u f s-op u g s|≤row (t u)*b := by
  unfold op
  split_ifs with hs
  · rw [←sub_div,abs_div,abs_of_pos (denPos _),←rowU u hu,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (denPos _).le
    let D := fun k => grp s hs k f-grp s hs k g
    have eqn : a1 u*grp s hs 1 f+a3 u*grp s hs 3 f+a5 u*grp s hs 5 f-
        (a1 u*grp s hs 1 g+a3 u*grp s hs 3 g+a5 u*grp s hs 5 g)=
        (a1 u*D 1+a3 u*D 3)+a5 u*D 5 := by dsimp [D]; ring
    rw [eqn]
    apply (abs_add _ _).trans
    apply (add_le_add_right (abs_add _ _) _).trans
    simp only [abs_mul]
    have e (k : ℕ) : |D k|≤(6.choose k:ℝ)*b := grpBound s hs k f g b δ
    have h1 := mul_le_mul_of_nonneg_left (e 1) (abs_nonneg (a1 u))
    have h3 := mul_le_mul_of_nonneg_left (e 3) (abs_nonneg (a3 u))
    have h5 := mul_le_mul_of_nonneg_left (e 5) (abs_nonneg (a5 u))
    norm_num [Nat.choose] at h1 h3 h5
    linarith only [h1,h3,h5]
  · simp only [sub_self,abs_zero]; exact mul_nonneg (by unfold row; positivity) hb

theorem error (K : ℝ) (hk : 0≤K) (hu : 0≤K.tanh) (n : ℕ) (s : A) :
    |C K s-approx K.tanh n s|≤(row (t K.tanh))^n := by
  induction n generalizing s with
  | zero => simpa [approx] using Cbound s K hk
  | succ n ih =>
    rw [approx,fixed K hk s,pow_succ,mul_comm ((row (t K.tanh))^n)]
    exact lip _ hu _ _ _ (pow_nonneg (by unfold row; positivity) _) ih s

theorem contracted (K : ℝ) (hk : 0≤K) (hu : 0≤K.tanh) (h : t K.tanh≤5/16) (n : ℕ) (s : A) :
    |C K s-approx K.tanh n s|≤(5215/5296:ℝ)^n := by
  apply (error K hk hu n s).trans
  apply pow_le_pow_left (by unfold row; positivity) (certified (by unfold t; positivity) h)
end
end WalshIter105
#print axioms WalshIter105.contracted
