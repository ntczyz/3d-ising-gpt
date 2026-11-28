import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ThinPaths105
open BigOperators Filter
noncomputable section

def words (d p : ℕ) := (d+2*p).choose p

theorem ratio (d p : ℕ) :
    words d (p+1)*(p+1)*(d+p+1) = words d p*(d+2*p+1)*(d+2*p+2) := by
  let n := d+2*p
  have h1 := Nat.succ_mul_choose_eq (n+1) p
  have h2 := Nat.choose_mul_succ_eq n p
  have sub : n+1-p=d+p+1 := by dsimp [n]; omega
  rw [sub] at h2
  change (n+2).choose (p+1)*(p+1)*(d+p+1) = n.choose p*(n+1)*(n+2)
  rw [←h1, mul_assoc,←h2]
  simp only [Nat.succ_eq_add_one]
  ring

theorem number_bound (d p : ℕ) : words d p ≤ (2*(d+2))^p := by
  induction p with
  | zero => simp [words]
  | succ p ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    apply le_of_mul_le_mul_right (a:=(p+1)*(d+p+1)) _ (by positivity)
    rw [←mul_assoc (words d (p+1)),ratio]
    have a : d+2*p+2≤2*(d+p+1) := by omega
    have b : d+2*p+1≤(d+2)*(p+1) := by nlinarith
    have t := Nat.mul_le_mul_left (words d p) (Nat.mul_le_mul b a)
    nlinarith only [t]

theorem backwards (d : ℕ) (v : ℝ) (hv : 0≤v)
    (small : 2*((d:ℝ)+2)*v^2<1) :
    ∑' p : ℕ, (words d (p+1):ℝ)*v^(2*(p+1)) ≤
      (2*((d:ℝ)+2)*v^2)/(1-2*((d:ℝ)+2)*v^2) := by
  let q := 2*((d:ℝ)+2)*v^2
  have hq : 0≤q := by dsimp [q]; positivity
  have term (p : ℕ) : (words d (p+1):ℝ)*v^(2*(p+1))≤q^p*q := by
    rw [←pow_succ]
    dsimp only [q]
    rw [mul_pow,pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast number_bound d (p+1)
  have geo := (summable_geometric_of_lt_one hq small).mul_right q
  have summ := Summable.of_nonneg_of_le (fun p => by positivity) term geo
  have ts := tsum_le_tsum term summ geo
  rw [tsum_mul_right,tsum_geometric_of_lt_one hq small] at ts
  simpa only [div_eq_mul_inv,mul_comm q] using ts

def plus (v : List ℝ) := (v.map (fun t => 1+t)).prod
def minus (v : List ℝ) := (v.map (fun t => 1-t)).prod
def even (v : List ℝ) := (plus v + minus v)/2
def oddPart (v : List ℝ) := (plus v - minus v)/2

theorem star (u : ℝ) (hu : 0≤u) (l : List ℝ) (h : ∀ t ∈ l, |t|≤u) :
    |even l|≤even (List.replicate l.length u) ∧
      |oddPart l|≤oddPart (List.replicate l.length u) := by
  have ev (t : ℝ) (v : List ℝ) : even (t::v)=even v+t*oddPart v := by
    simp [even,oddPart,plus,minus]; ring
  have od (t : ℝ) (v : List ℝ) : oddPart (t::v)=oddPart v+t*even v := by
    simp [even,oddPart,plus,minus]; ring
  induction l with
  | nil => norm_num [even,oddPart,plus,minus]
  | cons t l ih =>
    obtain ⟨be,bo⟩ := ih (fun a ha => h a (by simp [ha]))
    have ht := h t (by simp)
    simp only [List.length_cons,List.replicate_succ,ev,od]
    constructor
    · apply (abs_add _ _).trans
      rw [abs_mul]
      exact add_le_add be (mul_le_mul ht bo (abs_nonneg _) hu)
    · apply (abs_add _ _).trans
      rw [abs_mul]
      exact add_le_add bo (mul_le_mul ht be (abs_nonneg _) hu)

theorem six_star (u : ℝ) (hu : 0≤u) (h1 : u≤1) (v : List ℝ) (len : v.length=6)
    (h : ∀ t∈v, |t|≤u) : even v ≤ 1+31*u^2 := by
  have bound := (le_abs_self _).trans (star u hu v h).1
  rw [len] at bound
  have ev : even (List.replicate 6 u)=1+15*u^2+15*u^4+u^6 := by
    simp [even,plus,minus,List.replicate_succ]; ring
  rw [ev] at bound
  have a : u^4≤u^2 := pow_le_pow_of_le_one hu h1 (by decide)
  have b : u^6≤u^2 := pow_le_pow_of_le_one hu h1 (by decide)
  linarith

end
end ThinPaths105
