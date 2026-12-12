import Bridge154Inter
import Mean153
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank Disjoint153 IsingPair150 Real
open Pauli149 (Mat plus T)
noncomputable section
namespace Bridge154
variable {I J α : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => Config J
local notation "S" => Config (I ⊕ J)

def adapt (M : Sq α) (z s : ℝ) (f : Step α) : Step α :=
  fun i j q => z*M i j*(1+s*f i j q)

def tally (f : Step α) (q : List α) : α → List α → ℝ
  | _, [] => 0
  | i, j::p => f i j (p++q) + tally f q j p

variable {s z y : ℝ}

theorem cost_exp {M : Mat I} {f : Step (Config I)} (small : |s|≤1/2)
    (hf : ∀ i j q, |f i j q|≤1) (z : ℝ) (i j : U) (a q : List U) :
    cost (adapt M z s f) j q i a =
      (z^(a++[j]).length * productPath M i (a++[j])) *
      exp (tally (fun u v r => log (1+s*f u v r)) q i (a++[j])) := by
  induction a generalizing i with
  | nil => simp [cost,adapt,productPath,tally,exp_log (tilt_pos small (hf _ _ _))]
  | cons x a ih =>
    rw [cost,ih,List.cons_append,productPath,List.length_cons,pow_succ,
      tally,List.append_assoc,List.singleton_append,exp_add,exp_log (tilt_pos small (hf _ _ _))]
    unfold adapt
    ring

theorem tally_low {f : Step α} (small : |s|≤1/2) (hf : ∀ i j q, |f i j q|≤1)
    (i : α) (p q : List α) :
    s*tally f q i p - 2*s^2*p.length ≤ tally (fun u v r => log (1+s*f u v r)) q i p := by
  induction p generalizing i with
  | nil => simp [tally]
  | cons j p ih =>
    rw [tally,tally,List.length_cons,Nat.cast_succ]
    linarith [ih j,tilt_log small (hf i j (p++q))]

theorem cost_lower {M : Mat I} {f : Step (Config I)} (zp : 0<z) (yp : 0<y)
    (nn : Positive M) (small : |s|≤1/2) (hf : ∀ i j q,|f i j q|≤1)
    (a q : List U) :
    s*(law M y (a++[plus])*tally f q plus (a++[plus])) -
       (log y-log z + 2*s^2)*(law M y (a++[plus])*span (a++[plus])) ≤
    cost (adapt M z s f) plus q plus a - law M y (a++[plus]) := by
  let p := a++[plus]
  let L := tally (fun u v r => log (1+s*f u v r)) q plus p
  let B := L+(log z-log y)*span p
  have eq : cost (adapt M z s f) plus q plus a = law M y p * exp B := by
    have e : exp ((log z-log y)*span p) = z^p.length/y^p.length := by
      rw [span,sub_mul,exp_sub,mul_comm (log z),mul_comm (log y),←log_pow,←log_pow,
        exp_log (pow_pos zp _),exp_log (pow_pos yp _)]
    rw [cost_exp small hf,law]
    dsimp only [B,L]
    rw [exp_add,e]
    dsimp only [p]
    field_simp
    ring
  have low : s*tally f q plus p - (log y-log z+2*s^2)*span p ≤ exp B - 1 := by
    have h := add_one_le_exp B
    dsimp only [B,L,span] at h ⊢
    linarith [tally_low small hf plus p q]
  have pos : 0≤law M y p := mul_nonneg (pow_pos yp _).le (path_pos nn _ _)
  rw [eq]
  change s*(law M y p*tally f q plus p) - _*(law M y p*span p) ≤ _ - law M y p
  linarith only [mul_le_mul_of_nonneg_left low pos]

theorem word_mass (M : Mat I) (y : ℝ) (R : ℕ) (l : List I) :
    ∑ a ∈ words R l, law M y (a++[plus]) = test R l M y := by
  rw [first_return_sum]
  simp [law,product_join,productPath,travel]

def single (M : Mat I) (y : ℝ) (R : ℕ) (l : List I) (F : List U → ℝ) :=
  ∑ a ∈ words R l, law M y (a++[plus]) * F (a++[plus])

theorem single_eq (M : Mat I) (y : ℝ) (R : ℕ) (l : List I) (F : List U → ℝ) :
    single M y R l F = total M y R l 1 F := by
  rw [total,pack,pack,via,sum_image]
  · simp [sum_product,single]
  · intro a ha b hb e
    have h := avoid_one (word_bound R l a.1 (mem_product.mp ha).1).2.2
    have g := avoid_one (word_bound R l b.1 (mem_product.mp hb).1).2.2
    obtain ⟨p,_,r⟩ := split_first (x:=plus) (y:=plus) h g (by simp) (by simp) e
    exact Prod.ext p r

theorem adaptive_mean {M : Mat I} {f : Step (Config I)} (zp : 0<z)
    (nn : Positive M) (small : |s|≤1/2) (hf : ∀ i j q,|f i j q|≤1)
    {R : ℕ} {l : List I} (root : IsRoot M l R y) (q : List U)
    (top : ∑ a ∈ words R l, cost (adapt M z s f) plus q plus a ≤ 1) :
    s*(single M y R l (tally f q plus) / single M y R l span) ≤ log y-log z+2*s^2 := by
  have b := sum_le_sum (s:=words R l) (fun a _ => cost_lower zp root.1 nn small hf a q)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,word_mass,root.2] at b
  have len : 0<single M y R l span := by
    rw [single_eq]
    exact span_pos nn root.1 (Nat.succ_pos _) root.2
  rw [←mul_div_assoc,div_le_iff len]
  exact sub_nonpos.mp (b.trans (sub_nonpos.mpr top))

#print axioms adaptive_mean
#print axioms single_eq
end Bridge154
