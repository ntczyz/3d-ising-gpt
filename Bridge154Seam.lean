import Bridge154Reach
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank
open Pauli149 (Mat plus T)
noncomputable section
namespace Bridge154
variable {I α : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I

def residual (F H : List α → ℝ) : Step α :=
  fun i j q => (F (i::j::q) - H (j::q))/2

theorem telescope (F H : List α → ℝ) (x : α) (a : List α) (j : α) (q : List α) :
    2*tally (residual F H) q x (a++[j]) =
      look F (a++[j]) q - look H (a++[j]) q + F (x::((a++[j])++q)) - F (j::q) := by
  induction a generalizing x with
  | nil => simp [tally,look,residual]; ring
  | cons i a ih =>
    rw [List.cons_append,tally,look,look,List.cons_append,residual,mul_add,ih]
    ring

variable {M : Mat I} {z : ℝ} {R n : ℕ} {l : List I}

theorem seam (root : test R l M z=1) {F : List U → ℝ} (pre : Pref (n+1) F)
    (H : List U → ℝ) :
    2 * reach M z R l n (fun q => single M z R l (tally (residual F H) q plus)) =
      raw M z R l n F - raw M z R l n H := by
  have shift := reach_stable root (F:=fun v => F (plus::v)) (n:=n)
    (fun p q h => pre (plus::p) q (by simpa using h))
  rw [reach_flip] at shift
  have e (q : List U) :
      2 * single M z R l (tally (residual F H) q plus) =
      single M z R l (fun p => look F p q) - single M z R l (fun p => look H p q)
        + single M z R l (fun p => F (plus::(p++q))) - F (plus::q) := by
    have c : F (plus::q) = ∑ a ∈ words R l, law M z (a++[plus])*F (plus::q) := by
      rw [←sum_mul,word_mass,root,one_mul]
    simp only [single,mul_sum]
    rw [c,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [mul_left_comm,telescope]
    ring
  simp only [reach] at shift
  simp only [raw,reach,mul_sum,mul_left_comm (2:ℝ) (law _ _ _),e,mul_sub,mul_add,
    sum_add_distrib,sum_sub_distrib]
  rw [shift,add_sub_cancel_right]

theorem peel (root : test R l M z=1) {F H : List U → ℝ}
    (pre : Pref (n+2) F) (pre' : Pref (n+1) H) :
    localMean M z R l (n+1) F - localMean M z R l n H =
      2 * reach M z R l (n+1) (fun q =>
        single M z R l (tally (residual F H) q plus) / single M z R l span) := by
  rw [localMean,localMean,←raw_stable root pre',←sub_div,←seam root pre,mul_div_assoc]
  simp only [reach,sum_div,mul_div_assoc]

theorem reach_bound (nn : Positive M) (root : IsRoot M l R z)
    {F : List U → ℝ} {L : ℝ} (bound : ∀ q, |F q| ≤ L) :
    |reach M z R l n F| ≤ L := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  have u : ∀ q,0≤law M z q := fun q => mul_nonneg (pow_pos root.1 _).le (path_pos nn _ _)
  refine le_trans (sum_le_sum (fun q _ => ?_ : ∀ q ∈ pack plus (words R l) n,
      |law M z q * F q| ≤ law M z q * L)) ?_
  · rw [abs_mul,abs_of_nonneg (u q)]
    exact mul_le_mul_of_nonneg_left (bound _) (u q)
  · rw [←sum_mul,law_mass _ _ root.2,one_mul]

#print axioms telescope
#print axioms seam
#print axioms peel
#print axioms reach_bound
end Bridge154
