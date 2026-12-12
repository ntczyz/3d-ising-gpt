import PrefixDecay151
open Finset Mirror150 Tile148 Return150 Fold151Rank Words151 Real
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace Restart151

theorem budget_one {a L : ℝ} (ha : 1<a) (hl : 1≤L) : 1 ≤ budget a L := by
  rw [budget,one_le_div (Real.log_pos ha)]
  apply Real.log_le_log (zero_lt_one.trans ha)
  nlinarith

theorem ratio_spec {B : ℝ} (hb : 1≤B) : 0≤1-1/B ∧ 1-1/B<1 := by
  have hp := zero_lt_one.trans_le hb
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr hb),sub_lt_self _ (by positivity)⟩

theorem decay {I : Type*} (H : List I → ℝ) (S : List I → List I → ℝ)
    {B : ℝ} (hb : 1≤B) (l : List I)
    (major : ∀ u w, u++w=l → S u w ≤ B*H u)
    (split : ∀ u w i, S u (i::w)=H u+S (u++[i]) w)
    (u w : List I) (e : u++w=l) :
    S u w ≤ B*(1-1/B)^u.length * H [] := by
  induction u using List.reverseRecOn generalizing w with
  | nil =>
    simpa only [List.length_nil,pow_zero,mul_one] using major [] w e
  | append_singleton u i ih =>
    have ep : u++(i::w)=l := by simpa only [List.append_assoc,List.singleton_append] using e
    have hp := zero_lt_one.trans_le hb
    have hh : S u (i::w)/B ≤ H u :=
      (div_le_iff hp).mpr (by rw [mul_comm]; exact major _ _ ep)
    have h := mul_le_mul_of_nonneg_left (ih _ ep) (ratio_spec hb).1
    calc
      S (u++[i]) w ≤ (1-1/B)*S u (i::w) := by
        rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
        linarith [split u w i]
      _ ≤ _ := by
        rw [List.length_append,List.length_singleton,pow_succ]
        exact h.trans_eq (by ring)

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q z : ℝ}

theorem tail_bound (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w)
    (n : ℕ) (root : IsRoot (T t q E) (u++w) (n+2) z) (m : ℕ) :
    let B := budget (factor q D) (loss (q^(D+2)) (n+1))
    total (T t q E) z (n+2) (u++w) (m+1) (bill (hit u)) /
      total (T t q E) z (n+2) (u++w) (m+1) span ≤ B*(1-1/B)^u.length := by
  let B := budget (factor q D) (loss (q^(D+2)) (n+1))
  let P := total (T t q E) z (n+2) (u++w) (m+1)
  have nn : Positive (T t q E) := fun x y => (entry_pos t q ht lt hq E x y).le
  have b : 1≤B := budget_one (factor_spec q D (by linarith)).1
    ((loss_spec _ _).elim le_of_lt (fun k => k.1.le))
  have maj (v r : List I) (e : v++r=u++w) :
      P (bill (suffix v r)) ≤ B*P (bill (hit v)) := by
    dsimp only [P]
    rw [←e]
    exact mean_prefix ht lt hq hc E D hd v r (e.symm ▸ nd) (by rw [e]; exact all) n
      (e.symm ▸ root) (m+1)
  have step := decay (fun v => P (bill (hit v))) (fun v r => P (bill (suffix v r)))
    b _ maj (contribution_split _ _ _ _ _) u w rfl
  have pos : 0<P span := span_pos nn root.1 (Nat.succ_pos _) root.2
  apply (div_le_iff pos).mpr
  dsimp only [P] at step
  rw [full_count] at step
  exact (count_le _ nn root.1 _ _ _ _ _).trans step

#print axioms budget_one
#print axioms ratio_spec
#print axioms decay
#print axioms tail_bound
end Restart151
