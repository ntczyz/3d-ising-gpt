import Cost151
open Finset Mirror150 Tile148 Return150 Fold151Rank Words151 Real
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace Restart151
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q z : ℝ} {E : Finset (I × I)}
theorem bill_nonneg (g : Config I → ℝ) (nn : ∀ i, 0≤g i) (p : List (Config I)) :
    0 ≤ bill g p := by
  induction p with
  | nil => exact le_rfl
  | cons i _ ih => exact add_nonneg (nn i) ih

theorem mass_nonneg {M : Mat I} (nn : Positive M) (hz : 0<z)
    (R : ℕ) (l : List I) (m : ℕ) (g : Config I → ℝ) (ng : ∀ x, 0≤g x) :
    0 ≤ total M z R l m (bill g) := by
  exact sum_nonneg fun w _ => mul_nonneg (mul_nonneg (pow_nonneg hz.le _) (path_pos nn _ _))
    (bill_nonneg g ng w)

theorem mean_prefix (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w)
    (n : ℕ) (root : IsRoot (T t q E) (u++w) (n+2) z) (m : ℕ) :
    let a := factor q D
    let L := loss (q^(D+2)) (n+1)
    total (T t q E) z (n+2) (u++w) m (bill (suffix u w)) ≤
      budget a L * total (T t q E) z (n+2) (u++w) m (bill (hit u)) := by
  have ta := tilt_test ht lt hq hc E D hd u w nd all n root
  obtain ⟨r,rp,rl,k⟩ := ta
  let a := factor q D
  have ap : 1<a := (factor_spec q D (show 0<q by linarith)).1
  have p : Positive (T t q E) := fun i j => (entry_pos t q ht lt hq E i j).le
  have a0 := zero_lt_one.trans ap
  have tp : 0<2*a*r := by positivity
  have cost := prefix_cost root.1 p a0 tp u w (n+2) m root.2 k
  have b := mass_nonneg p root.1 (n+2) (u++w) m (hit u)
    (by intro j; unfold hit; split <;> norm_num)
  dsimp only [budget]
  rw [div_mul_eq_mul_div,le_div_iff (Real.log_pos ap),mul_comm _ (log a)]
  exact cost.trans (mul_le_mul_of_nonneg_right
    (log_le_log tp (mul_le_mul_of_nonneg_left rl (by positivity))) b)

theorem prefix_split (u w : List I) (i : I) (y : Config I) :
    suffix u (i::w) y = hit u y + suffix (u++[i]) w y := by
  have h : active (u++[i]) y = (active u y && pin i y) := by
    unfold active
    rw [pass_append]
    rfl
  unfold hit suffix
  rw [h,rank]
  cases e : active u y <;> cases p : pin i y <;> simp [e,p,add_comm]

theorem contribution_split (M : Mat I) (z : ℝ) (R m : ℕ)
    (l u w : List I) (i : I) :
    total M z R l m (bill (suffix u (i::w))) =
      total M z R l m (bill (hit u)) + total M z R l m (bill (suffix (u++[i]) w)) := by
  have eq (p : List (Config I)) :
      bill (suffix u (i::w)) p=bill (hit u) p + bill (suffix (u++[i]) w) p := by
    induction p with
    | nil => simp [bill]
    | cons y _ ih => rw [bill,bill,bill,ih,prefix_split]; ring
  simp only [total,eq,mul_add,sum_add_distrib]

theorem full_count (M : Mat I) (z : ℝ) (R m : ℕ) (l : List I) :
    total M z R l m (bill (hit []))=total M z R l m span := by
  have eq (p : List (Config I)) : bill (hit []) p=span p := by
    induction p with
    | nil => simp [bill,span]
    | cons y p ih =>
      rw [bill,ih]
      simp [span,hit,active,passed,add_comm]
  simp only [total,eq]

theorem count_le (M : Mat I) (nn : Positive M) (hz : 0<z)
    (R m : ℕ) (l u w : List I) :
    total M z R l m (bill (hit u)) ≤ total M z R l m (bill (suffix u w)) := by
  cases w with
  | nil =>
    have h : suffix u []=hit u := by
      funext x
      simp [suffix,hit,rank]
    rw [h]
  | cons i w =>
    rw [contribution_split]
    refine le_add_of_nonneg_right (mass_nonneg nn hz _ _ _ _ ?_)
    intro x
    unfold suffix
    split <;> positivity

#print axioms mean_prefix
#print axioms contribution_split
#print axioms count_le
end Restart151

