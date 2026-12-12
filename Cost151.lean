import Lift151
open Finset Mirror150 Tile148 Return150 Fold151Rank Words151 Real
open Pauli149 (Mat plus)
open scoped Matrix BigOperators
noncomputable section
namespace Restart151
variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

def bill (g : J → ℝ) : List J → ℝ
  | [] => 0
  | y::l => g y+bill g l

def hit (u : List I) (x : Config I) : ℝ := if active u x then 1 else 0
def suffix (u w : List I) (x : Config I) : ℝ :=
  if active u x then rank w x else 0

theorem weight_path (M : Mat I) (d : Config I → ℝ) (hd : ∀ x, 0<d x)
    (x : Config I) (p : List (Config I)) :
    productPath (M * Matrix.diagonal d) x p =
      productPath M x p * exp (bill (fun y => log (d y)) p) := by
  induction p generalizing x with
  | nil => simp [productPath,bill]
  | cons y p ih =>
    rw [productPath,productPath,Matrix.mul_diagonal,ih,bill,exp_add,exp_log (hd y)]
    ring

theorem tilt_bill (u w : List I) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (p : List (Config I)) :
    bill (fun y => log (tilt u w a b y)) p =
      log a * bill (suffix u w) p - log b * bill (hit u) p := by
  induction p with
  | nil => simp [bill]
  | cons y l ih =>
    rw [bill,bill,bill,ih]
    cases h : active u y
    · simp [hit,suffix,tilt,h]
    · rw [tilt,if_pos h,Real.log_mul (inv_ne_zero hb.ne') (pow_ne_zero _ ha.ne'),
          log_inv,log_pow,hit,if_pos h,suffix,if_pos h]
      ring

theorem prefix_cost {M : Mat I} {z a b : ℝ} (hz : 0<z)
    (nn : Positive M) (ha : 0<a) (hb : 0<b)
    (u w : List I) (R m : ℕ) (root : test R (u++w) M z=1)
    (test_bound : test R (u++w) (M * Matrix.diagonal (tilt u w a b)) z ≤ 1) :
    log a * total M z R (u++w) m (bill (suffix u w)) ≤
      log b * total M z R (u++w) m (bill (hit u)) := by
  have pos : ∀ y, 0 < tilt u w a b y := by
    intro y
    unfold tilt
    split <;> positivity
  let M' := M * Matrix.diagonal (tilt u w a b)
  have nn' : Positive M' := by
    intro i j
    dsimp only [M']
    rw [Matrix.mul_diagonal]
    exact mul_nonneg (nn i j) (pos _).le
  let S := pack plus (words R (u++w)) m
  have upper : ∑ p ∈ S, law M' z p ≤ 1 := by
    have eq := power_sum R (u++w) M' z m
    exact eq.symm.le.trans (pow_le_one m (nonnegative_test nn' hz.le _ _) test_bound)
  have mass : ∑ p ∈ S, law M z p=1 := law_mass R m root
  have row (p : List (Config I)) :
      log a * (law M z p * bill (suffix u w) p) -
      log b * (law M z p * bill (hit u) p) ≤ law M' z p - law M z p := by
    have np : 0 ≤ law M z p := mul_nonneg (pow_nonneg hz.le _) (path_pos nn _ _)
    have eq : law M' z p = law M z p * exp
        (log a * bill (suffix u w) p-log b * bill (hit u) p) := by
      unfold law
      dsimp only [M']
      rw [weight_path M _ pos,tilt_bill _ _ _ _ ha hb,mul_assoc]
    rw [eq]
    linarith [mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (log a*bill (suffix u w) p - log b*bill (hit u) p)) np]
  have k := sum_le_sum (s:=S) (fun i _ => row i)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,mass] at k
  exact sub_nonpos.mp (k.trans (sub_nonpos.mpr upper))

#print axioms weight_path
#print axioms prefix_cost
end Restart151
