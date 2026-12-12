import Fold151RankGeneral

open Finset Mirror150 Tile148 Return150 Pauli149 Words151 Real IsingPair150
open scoped BigOperators Matrix
noncomputable section
namespace Fold151Rank

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => Config I
variable {M : Mat I} {l : List I} {h : Config I → ℝ} {α c a z L : ℝ}

def total (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (m : ℕ)
    (f : List X → ℝ) := ∑ w ∈ pack plus (words R l) m, law M z w * f w
def span (w : List X) : ℝ := w.length
def value (l : List I) (w : List X) : ℝ := score l w
def budget (a L : ℝ) := log (2*a*L)/log a

theorem law_mass (R m : ℕ) (root : test R l M z = 1) :
    (∑ w ∈ pack plus (words R l) m, law M z w)=1 := by
  have b := power_sum R l M z m
  rw [root,one_pow] at b
  exact b.symm

theorem span_pos (pos : Positive M) (hz : 0<z) {R m : ℕ}
    (hm : 0<m) (root : test R l M z = 1) :
    0 < total M z R l m span := by
  have aux (w : List X) (hw : w ∈ pack plus (words R l) m) :
      law M z w ≤ law M z w * span w := by
    have h1 : 1≤span w := by
      unfold span
      exact_mod_cast (show 1≤w.length from hm.trans_le (pack_bound R l m w hw).1)
    exact le_mul_of_one_le_right (mul_nonneg (pow_pos hz _).le (path_pos pos _ _)) h1
  have b := sum_le_sum aux
  rw [law_mass R m root] at b
  exact zero_lt_one.trans_le b

theorem general_sum (k : Kernel M l h α c)
    (ha : 1<a) (step : 2*(a-1)*c^2≤1) (R m : ℕ)
    (hz : 0<z) (root : test R l M z = 1) (upper : α*z≤L) :
    total M z R l m (value l) ≤ budget a L * total M z R l m span := by
  have a0 : 0<a := zero_lt_one.trans ha
  have ap := k.ap
  have tp : 0<2*a*α*z := by positivity
  have lm : log (2*a*α*z) ≤ log (2*a*L) := by
    apply log_le_log tp
    rw [mul_assoc (2*a)]
    exact mul_le_mul_of_nonneg_left upper (by positivity)
  have point (w : List X) :
      log a*(law M z w*value l w) - log (2*a*L)*(law M z w*span w) ≤
      law M z w * (a^score l w/(2*a*α*z)^w.length) - law M z w := by
    have b := log_le_sub_one_of_pos (div_pos (pow_pos a0 (score l w)) (pow_pos tp w.length))
    rw [log_div (pow_pos a0 _).ne' (pow_pos tp _).ne',log_pow,log_pow] at b
    have p : 0≤law M z w := mul_nonneg (pow_pos hz _).le (path_pos k.pos _ _)
    have b' := mul_le_mul_of_nonneg_left lm (Nat.cast_nonneg (α:=ℝ) w.length)
    unfold span value
    nlinarith only [mul_le_mul_of_nonneg_left b p,mul_le_mul_of_nonneg_left b' p]
  have cmp := sum_le_sum (s:=pack plus (words R l) m) (fun w _ => point w)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,law_mass R m root] at cmp
  have low := tilted_pack k ha.le step R m hz
  have fin : log a * total M z R l m (value l) ≤ log (2*a*L) * total M z R l m span := by
    unfold total
    linarith only [cmp,low]
  rw [budget,div_mul_eq_mul_div,le_div_iff (log_pos ha),mul_comm]
  exact fin

theorem general_mean (k : Kernel M l h α c)
    (ha : 1<a) (step : 2*(a-1)*c^2≤1) {R m : ℕ}
    (hm : 0<m) (hz : 0<z) (root : test R l M z = 1) (upper : α*z≤L) :
    total M z R l m (value l) / total M z R l m span ≤ budget a L := by
  rw [div_le_iff (span_pos k.pos hz hm root)]
  exact general_sum k ha step R m hz root upper

theorem physical_kernel {t q : ℝ} {E : Finset (I × I)} (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D) (nd : l.Nodup) :
    Kernel (T t q E) l h α (q^(D+2)) where
  pos i j := (entry_pos t q ht lt hq E i j).le
  h0 x := (eig.positive x).le
  hp := eig.positive _
  eig := funext eig.eigen
  ap := eig.root
  nd := nd
  stab i _ := actual t q ht lt hq hc E i (hd i)

theorem physical_mean {t q : ℝ} {E : Finset (I × I)} (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D) (nd : l.Nodup)
    {R m : ℕ} (hm : 0<m) (hz : 0<z) (root : test R l (T t q E) z = 1) (upper : α*z≤L) :
    total (T t q E) z R l m (value l) / total (T t q E) z R l m span ≤
      budget (factor q D) L := by
  obtain ⟨ha,hs⟩ := factor_spec q D (zero_lt_one.trans_le hq)
  exact general_mean (physical_kernel eig ht lt hq hc D hd nd) ha hs hm hz root upper

#print axioms law_mass
#print axioms span_pos
#print axioms general_sum
#print axioms general_mean
#print axioms physical_mean
end Fold151Rank
