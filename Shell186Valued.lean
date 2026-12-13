import Growth148
import Mathlib.Algebra.Polynomial.Derivative

/- Multiplicative size on the coefficient ring. The application uses the
   exponential of pole order in temperature, with size zero for zero. -/
namespace Temp186
open MovingPole148 PowerSeries Finset Growth148
open scoped BigOperators
noncomputable section

structure Gauge (R : Type*) [CommRing R] where
  w : R → ℝ
  pos : ∀ r, 0 ≤ w r
  zero : w 0 = 0
  one : w 1 = 1
  neg : ∀ r, w (-r) = w r
  mul : ∀ r s, w (r*s) = w r * w s
  add : ∀ r s, w (r+s) ≤ w r + w s

variable {R I : Type*} [CommRing R] {a : ℕ → ℝ}

theorem Gauge.sum (v : Gauge R) {J : Type*} (f : J → R) (s : Finset J) :
    v.w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v.w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (v.add _ _).trans (add_le_add le_rfl ih)

abbrev Relation (R I : Type*) [CommRing R] := Expr (PowerSeries R) I

def bounded (v : Gauge R) : Relation R I → Prop
  | .con x => ∃ C : ℝ, 0 < C ∧ ∀ k, v.w (coeff R k x) ≤ C
  | .var _ => True
  | .add p q => bounded v p ∧ bounded v q
  | .mul p q => bounded v p ∧ bounded v q

def tail (x : (PowerSeries R)) (n : ℕ) : (PowerSeries R) := PowerSeries.mk (fun k => coeff R (n+k) x)
def cut (x : (PowerSeries R)) (N : ℕ) := x-X^(N+1)*tail x (N+1)

theorem cut_coeff (x : (PowerSeries R)) (N k : ℕ) :
    coeff R k (cut x N) = if k ≤ N then coeff R k x else 0 := by
  rw [cut,map_sub,coeff_X_pow_mul']
  by_cases hk : k ≤ N
  · rw [if_pos hk,if_neg (by omega),sub_zero]
  · rw [if_neg hk,if_pos (by omega),tail,coeff_mk,show N+1+(k-(N+1))=k by omega,sub_self]

def controlled (v : Gauge R) (a : ℕ → ℝ) (u : ℕ → (PowerSeries R)) :=
  ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ N k : ℕ, k ≤ 2*N →
    v.w (coeff R k (u N)) ≤ C*((N:ℝ)+1)^D*cap a N k

variable {v : Gauge R}

theorem control_sum (h : Moment a) {u w : ℕ → (PowerSeries R)}
    (hv : controlled v a u) (hw : controlled v a w) :
    controlled v a (fun N => u N + w N) := by
  obtain ⟨C,D,hC,vc⟩ := hv
  obtain ⟨B,F,hB,wc⟩ := hw
  refine ⟨C+B,D+F,add_pos hC hB,?_⟩
  intro N k hk
  have ho : 1 ≤ (N:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  rw [map_add,add_mul,add_mul]
  refine (v.add _ _).trans (add_le_add ((vc N k hk).trans ?_) ((wc N k hk).trans ?_))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right ho (Nat.le_add_right D F)) hC.le) (cap_pos h _ _).le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right ho (Nat.le_add_left F D)) hB.le) (cap_pos h _ _).le

theorem control_mul (h : Moment a) {u w : ℕ → (PowerSeries R)}
    (hv : controlled v a u) (hw : controlled v a w) :
    controlled v a (fun N => u N * w N) := by
  obtain ⟨C,D,hC,vc⟩ := hv
  obtain ⟨B,F,hB,wc⟩ := hw
  refine ⟨2*C*B,D+F+1,by positivity,?_⟩
  intro N k hk
  let W := C*((N:ℝ)+1)^D*(B*((N:ℝ)+1)^F)*cap a N k
  have hp : 0 < W := mul_pos (by positivity) (cap_pos h N k)
  rw [coeff_mul]
  refine (v.sum _ _).trans ((sum_le_card_nsmul _ _ W ?_).trans ?_)
  · rintro ⟨x,y⟩ hm
    rw [mem_antidiagonal] at hm
    change x+y=k at hm
    rw [v.mul]
    have wc' := wc N y (by omega)
    refine (mul_le_mul (vc N x (by omega)) wc' (v.pos _) ((v.pos _).trans (vc N x (by omega)))).trans ?_
    rw [mul_mul_mul_comm]
    dsimp only [W]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← hm]
    exact cap_product h (by omega)
  · rw [Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have aux : (k:ℝ)+1 ≤ 2*((N:ℝ)+1) := by
      have h' : (k:ℝ) ≤ 2*N := by exact_mod_cast hk
      linarith only [h']
    refine (mul_le_mul_of_nonneg_right aux hp.le).trans ?_
    dsimp only [W]
    rw [pow_succ,pow_add]
    exact le_of_eq (by ring)

def jetBound (v : Gauge R) (a : ℕ → ℝ) (f : I → (PowerSeries R)) :=
  ∀ i, ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ k : ℕ,
    v.w (coeff R k (f i)) ≤ C*((k:ℝ)+1)^D*a k

theorem remainder (h : Moment a) {f : I → (PowerSeries R)} (hf : jetBound v a f)
    (p : Relation R I) (hb : bounded v p) :
    controlled v a (fun N => ev (fun i => cut (f i) N) p) := by
  induction p with
  | con x =>
    obtain ⟨C,hC,hx⟩ := hb
    refine ⟨C,0,hC,?_⟩
    intro N k _
    simp only [ev,pow_zero,mul_one]
    have he : 1 ≤ cap a N k := by
      have hs := cap_mono h N (Nat.zero_le k)
      simpa [cap,h.unit] using hs
    exact (hx k).trans (le_mul_of_one_le_right hC.le he)
  | var i =>
    obtain ⟨C,D,hC,hf⟩ := hf i
    refine ⟨C,D,hC,?_⟩
    intro N k _
    simp only [ev,cut_coeff]
    split
    · rename_i hk
      rw [cap_le h hk]
      refine (hf k).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left (by positivity) ?_ D) hC.le) (h.pos _).le)
      exact add_le_add_right (Nat.cast_le.mpr hk) 1
    · rw [v.zero]
      exact (mul_pos (by positivity) (cap_pos h N k)).le
  | add p q ih jh =>
    exact control_sum h (ih hb.1) (jh hb.2)
  | mul p q ih jh =>
    exact control_mul h (ih hb.1) (jh hb.2)

variable [Fintype I] [DecidableEq I]

/-- At the first nonzero gradient order, a polynomial lower bound on the
    linearized expression contradicts cubic growth of the log moments. -/
theorem obstruction (h : Moment a) {f : I → (PowerSeries R)} (hf : jetBound v a f)
    {c : ℝ} (hc : 0 < c) (M : ℕ)
    (fast : ∀ m ≥ M, c * (m:ℝ)^3 ≤ Real.log (a (2*m)))
    (p : Relation R I) (hb : bounded v p) (d : ℕ)
    (lo : ∀ i, ∀ m < d, coeff R m (grad f p i) = 0)
    {δ : ℝ} (hδ : 0 < δ) (L : ℕ)
    (hi : ∀ n ≥ L, δ*a n ≤ v.w (∑ i, coeff R d (grad f p i)*coeff R n (f i))) :
    ev f p ≠ 0 := by
  intro rel
  obtain ⟨C,D,hC,rest⟩ := remainder h hf p hb
  apply too_fast a h.pos hc (div_pos (mul_pos hC (h.pos (d+1))) hδ)
    D M (d+1+L) fast
  intro N hN
  have key := first_pole_equation p f (fun i => tail (f i) (N+1)) (N+1) d
    (by omega) rel lo
  simp only [tail,coeff_mk,add_zero] at key
  have kp := congrArg v.w (eq_neg_of_add_eq_zero_left key)
  rw [v.neg] at kp
  have b := hi (N+1) (by omega)
  rw [← kp] at b
  have r := b.trans (rest N (d+(N+1)) (by omega))
  rw [cap,min_eq_left (by omega),show d+(N+1)-N=d+1 by omega] at r
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff hδ]
  linarith only [r]


#print axioms cut_coeff
#print axioms remainder
#print axioms obstruction
end
end Temp186
