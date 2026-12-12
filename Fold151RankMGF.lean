import Fold151Rank
import ReturnTest150
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset Mirror150 Tile148 IsingPair150 Return150 Pauli149
open scoped BigOperators Matrix
noncomputable section
namespace Fold151Rank

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => Config I

def keep (w : X → ℝ) (i : I) (x : X) := if pin i x then w x else 0
def miss (w : X → ℝ) (i : I) (x : X) := if pin i x then 0 else w x

theorem split_mass (w : X → ℝ) (i : I) :
    (∑ x, keep w i x)+(∑ x, miss w i x)=∑ x, w x := by
  rw [←sum_add_distrib]
  exact sum_congr rfl fun x _ => by cases e : pin i x <;> simp [e,keep,miss]

theorem compare_mass (w : X → ℝ) (i : I) {c : ℝ}
    (cmp : ∀ x, w x ≤ c*w (changeAt i x)) :
    (∑ x, keep w i x) ≤ c*(∑ x, miss w i x) := by
  let f := Equiv.ofBijective _ (change_twice i).bijective
  rw [←Equiv.sum_comp f (miss w i),mul_sum]
  apply sum_le_sum
  intro x _
  change keep w i x ≤ c*miss w i (changeAt i x)
  cases e : pin i x <;> simp [keep,miss,pin_self,e,cmp]

theorem moment (w : X → ℝ) (l : List I) (hl : l.Nodup)
    (pos : ∀ x, 0≤w x) (a c : ℝ) (ha : 1≤a) (step : 2*(a-1)*c≤1)
    (cmp : ∀ i∈l, ∀ x, w x ≤ c*w (changeAt i x)) :
    (∑ x, w x*a^rank l x) ≤ 2*a*(∑ x, w x) := by
  have ap : 0≤a := zero_le_one.trans ha
  induction l generalizing w with
  | nil =>
    simp only [rank,pow_one,←sum_mul]
    nlinarith only [mul_nonneg ap (sum_nonneg (s:=univ) (fun i _ => pos i))]
  | cons i l ih =>
    obtain ⟨hi,hrest⟩ := List.nodup_cons.mp hl
    have ks (x : X) : 0≤keep w i x := by
      cases e : pin i x <;> simp [keep,e,pos]
    have kc (j : I) (hj : j∈l) (x : X) :
        keep w i x ≤ c*keep w i (changeAt j x) := by
      have ne : j≠i := fun h => hi (h ▸ hj)
      cases e : pin i x <;> simp [keep,pin_other ne,e,cmp j (List.mem_cons_of_mem _ hj)]
    have b := ih (keep w i) hrest ks kc
    have m := compare_mass w i (cmp i (by simp))
    have ms : 0≤∑ x, miss w i x := by
      apply sum_nonneg
      intro x _
      cases e : pin i x <;> simp [e,miss,pos]
    have bound : 2*(a-1)*(∑ x, keep w i x) ≤ ∑ x, miss w i x := by
      apply le_trans (mul_le_mul_of_nonneg_left m (show 0≤2*(a-1) from mul_nonneg (by norm_num) (sub_nonneg.mpr ha)))
      rw [←mul_assoc]
      exact le_of_le_of_eq (mul_le_mul_of_nonneg_right step ms) (one_mul _)
    have decomp (x : X) :
        w x*a^rank (i::l) x = a*(miss w i x+keep w i x*a^rank l x) := by
      cases e : pin i x <;> simp [keep,miss,e,rank,pow_succ] <;> ring
    simp only [decomp,← mul_sum,sum_add_distrib]
    rw [←split_mass w i]
    nlinarith only [mul_le_mul_of_nonneg_left b ap,mul_le_mul_of_nonneg_left bound ap]

def boost (l : List I) (M : Mat I) (a : ℝ) : Mat I := fun i j => M i j * a^rank l j

variable {t q α : ℝ} {E : Finset (I × I)} {h : Config I → ℝ}

theorem boosted_row (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (l : List I) (nodup : l.Nodup)
    (a : ℝ) (ha : 1≤a) (step : 2*(a-1)*(q^(D+2))^2≤1)
    (x : X) :
    (boost l (T t q E) a *ᵥ h) x ≤ (2*a*α)*h x := by
  let w : X → ℝ := fun y => T t q E x y*h y
  have pos (y : X) : 0 ≤ w y := (mul_pos (entry_pos _ _ ht lt hq E _ _) (eig.positive y)).le
  have he : T t q E *ᵥ h = α • h := funext eig.eigen
  have cmp (i : I) (_ : i∈l) (y : X) : w y ≤ (q^(D+2))^2*w (changeAt i y) := by
    have u := actual t q ht lt hq hc E i (hd i)
    have b := u.eigen (fun j => (eig.positive j).le) eig.root he y
    have c := u.right x y
    dsimp only [w]
    refine le_trans (mul_le_mul c b (eig.positive y).le ((u.pos _ _).trans c)) ?_
    exact le_of_eq (by ring)
  have z := moment w l nodup pos a _ ha step cmp
  have hs : (∑ y, w y)=α*h x := eig.eigen _
  rw [hs,← mul_assoc] at z
  refine le_trans (le_of_eq ?_) z
  simp only [Matrix.mulVec,Matrix.dotProduct,boost, w]
  exact sum_congr rfl fun i _ => by ring

theorem boosted_test (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (l : List I) (all : ∀ i, i∈l) (nodup : l.Nodup)
    (a : ℝ) (ha : 1≤a) (step : 2*(a-1)*(q^(D+2))^2≤1)
    (R : ℕ) :
    test R l (boost l (T t q E) a) (2*a*α)⁻¹ ≤ 1 := by

  have ap := eig.root
  let B := boost l (T t q E) a
  have pos : Positive ((2*a*α)⁻¹ • B) := by
    intro i j
    change 0 ≤ (2*a*α)⁻¹ * (T t q E i j * a^rank l j)
    have p := entry_pos t q ht lt hq E i j
    positivity
  have major : Major ((2*a*α)⁻¹ • B) h := by
    intro x
    simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
    rw [inv_mul_le_iff (by positivity),←mul_assoc 2 a α]
    exact boosted_row eig ht lt hq hc D hd l nodup a ha step x
  have u := pass_major R pos (fun i => (eig.positive i).le) major l Pauli149.plus
  rw [scalar_read _ _ _ all h] at u
  apply le_of_mul_le_mul_right _ (eig.positive Pauli149.plus)
  rw [one_mul]
  exact u

def factor (q : ℝ) (D : ℕ) := 1+(2*(q^(D+2))^2)⁻¹

theorem factor_spec (q : ℝ) (D : ℕ) (hq : 0<q) :
    1 < factor q D ∧ 2*(factor q D-1)*(q^(D+2))^2≤1 := by
  unfold factor
  refine ⟨lt_add_of_pos_right _ (by positivity),le_of_eq ?_⟩
  field_simp

#print axioms compare_mass
#print axioms moment
#print axioms boosted_row
#print axioms boosted_test
#print axioms factor_spec
end Fold151Rank


