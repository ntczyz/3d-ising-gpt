import MovingPole148
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A log-convex coefficient envelope and an obstruction to algebraic
    differential relations with a nonzero initial linearization. -/
namespace Growth148
open MovingPole148 PowerSeries Finset
open scoped BigOperators
noncomputable section

structure Moment (a : ℕ → ℝ) : Prop where
  unit : a 0 = 1
  pos : ∀ i, 0 < a i
  mono : Monotone a
  convex : ∀ i, a (i+1)^2 ≤ a i * a (i+2)

variable {a : ℕ → ℝ}

theorem transfer (h : Moment a) {x y : ℕ} (xy : x ≤ y) (k : ℕ) :
    a (x+k)*a y ≤ a x*a (y+k) := by
  have mono : Monotone (fun n => a (n+1) / a n) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [div_le_div_iff (h.pos n) (h.pos (n+1))]
    simpa [sq, mul_comm] using h.convex n
  induction k with
  | zero => simp
  | succ k ih =>
    have g := mono (Nat.add_le_add_right xy k)
    change a (x+k+1)/a (x+k) ≤ a (y+k+1)/a (y+k) at g
    calc
      a (x+k.succ)*a y = (a (x+k+1)/a (x+k))*(a (x+k)*a y) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (h.pos (x+k)).ne']
        rfl
      _ ≤ (a (y+k+1)/a (y+k))*(a x*a (y+k)) :=
        mul_le_mul g ih (mul_pos (h.pos _) (h.pos _)).le
          (div_pos (h.pos _) (h.pos _)).le
      _ = a x*a (y+k.succ) := by
        rw [mul_left_comm, div_mul_cancel₀ _ (h.pos (y+k)).ne']
        rfl

theorem together (h : Moment a) (x y : ℕ) : a x*a y ≤ a (x+y) := by
  simpa [h.unit, add_comm] using transfer h (Nat.zero_le y) x

def cap (a : ℕ → ℝ) (N k : ℕ) := a (min N k)*a (k-N)

theorem cap_le (h : Moment a) {N k : ℕ} (hk : k ≤ N) : cap a N k = a k := by
  simp [cap, min_eq_right hk, Nat.sub_eq_zero_of_le hk, h.unit]

theorem cap_pos (h : Moment a) (N k : ℕ) : 0 < cap a N k :=
  mul_pos (h.pos _) (h.pos _)

theorem cap_mono (h : Moment a) (N : ℕ) : Monotone (cap a N) := by
  intro x y xy
  exact mul_le_mul (h.mono (min_le_min le_rfl xy))
    (h.mono (Nat.sub_le_sub_right xy _)) (h.pos _).le (h.pos _).le

theorem left_cap (h : Moment a) {N x : ℕ} (hx : x ≤ N) (y : ℕ) :
    a x*cap a N y ≤ cap a N (x+y) := by
  by_cases hy : y ≤ N
  · rw [cap_le h hy]
    by_cases hz : x+y ≤ N
    · rw [cap_le h hz]
      exact together h x y
    · rw [cap, min_eq_left (by omega), mul_comm (a N)]
      have z := transfer h (show x+y-N ≤ y by omega) (N-y)
      rw [show x+y-N+(N-y) = x by omega, show y+(N-y) = N by omega] at z
      exact z
  · rw [cap, cap, min_eq_left (by omega), min_eq_left (by omega), mul_left_comm,
        show x+y-N=x+(y-N) by omega]
    exact mul_le_mul_of_nonneg_left (together h _ _) (h.pos _).le

theorem cap_product (h : Moment a) {N x y : ℕ} (s : x+y ≤ 2*N) :
    cap a N x * cap a N y ≤ cap a N (x+y) := by
  by_cases hx : x ≤ N
  · rw [cap_le h hx]
    exact left_cap h hx y
  · have hy : y ≤ N := by omega
    rw [mul_comm,add_comm,cap_le h hy]
    exact left_cap h hy x

theorem product_bound (h : Moment a) {N d : ℕ} (l : List ℕ)
    (each : ∀ i ∈ l, i ≤ N) (total : l.sum ≤ N+d) :
    (l.map a).prod ≤ a N * a d := by
  have aux (s : List ℕ) (hs : ∀ i ∈ s, i ≤ N) :
      (s.map a).prod ≤ cap a N s.sum := by
    induction s with
    | nil => simp [cap,h.unit]
    | cons i s ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      exact le_trans (mul_le_mul_of_nonneg_left (ih (fun k hk => hs k (by simp [hk])))
        (h.pos i).le) (left_cap h (hs i (by simp)) _)
  refine le_trans (aux l each) ((cap_mono h N total).trans ?_)
  simp [cap]

theorem too_fast (a : ℕ → ℝ) (pos : ∀ i, 0 < a i)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (D M N : ℕ)
    (fast : ∀ m ≥ M, c * (m:ℝ)^3 ≤ Real.log (a (2*m)))
    (slow : ∀ n ≥ N, a (n+1) ≤ C*((n:ℝ)+1)^D*a n) : False := by
  let A := max (max (Real.log C) (D:ℝ)) (Real.log (a N))
  have dA : (D:ℝ) ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have cA : Real.log C ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have na : 0 ≤ A := (Nat.cast_nonneg D).trans dA
  have bound (n : ℕ) (hn : N ≤ n) : Real.log (a n) ≤ A*((n:ℝ)+1)^2 := by
    induction n, hn using Nat.le_induction with
    | base =>
      refine le_trans (show Real.log (a N) ≤ A from le_max_right _ _) ?_
      exact le_mul_of_one_le_right na (one_le_pow_of_one_le (by linarith [(Nat.cast_nonneg (α:=ℝ) N)]) _)
    | succ n hn ih =>
      have hs := Real.log_le_log (pos _) (slow n hn)
      rw [Real.log_mul (by positivity) (pos n).ne',
          Real.log_mul hC.ne' (by positivity),Real.log_pow] at hs
      have lg := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)
      rw [Nat.cast_succ]
      have H := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg D)
      have J := mul_le_mul_of_nonneg_right dA (Nat.cast_nonneg n)
      linarith only [hs,ih,H,J,cA,na,mul_nonneg na (Nat.cast_nonneg n)]
  obtain ⟨k,hk⟩ := exists_nat_gt (9*A/c)
  let m := k+M+N+1
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
  have big : 9*A < (m:ℝ)*c := (div_lt_iff hc).mp (lt_of_lt_of_le hk hkm)
  have g := (fast m (by omega)).trans (bound (2*m) (by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat] at g
  have aux : (2*(m:ℝ)+1)^2 ≤ (3*(m:ℝ))^2 :=
    pow_le_pow_left (by positivity) (by linarith only [hm]) 2
  have g' := g.trans (mul_le_mul_of_nonneg_left aux na)
  have hm2 : 0 < (m:ℝ)^2 := pow_pos (by linarith only [hm]) _
  linarith only [g',mul_lt_mul_of_pos_right big hm2]

variable {I : Type*}
abbrev Series := PowerSeries ℝ
abbrev Relation (I : Type*) := Expr Series I

/-- Each constant of the expression has bounded coefficients.
    This includes every polynomial in the independent variable. -/
def bounded : Relation I → Prop
  | .con x => ∃ C : ℝ, 0 < C ∧ ∀ k, |coeff ℝ k x| ≤ C
  | .var _ => True
  | .add p q => bounded p ∧ bounded q
  | .mul p q => bounded p ∧ bounded q

def tail (x : Series) (n : ℕ) : Series := PowerSeries.mk (fun k => coeff ℝ (n+k) x)
def cut (x : Series) (N : ℕ) := x-X^(N+1)*tail x (N+1)

theorem cut_coeff (x : Series) (N k : ℕ) :
    coeff ℝ k (cut x N) = if k ≤ N then coeff ℝ k x else 0 := by
  rw [cut,map_sub,coeff_X_pow_mul']
  by_cases hk : k ≤ N
  · rw [if_pos hk,if_neg (by omega),sub_zero]
  · rw [if_neg hk,if_pos (by omega),tail,coeff_mk,show N+1+(k-(N+1))=k by omega,sub_self]

def controlled (a : ℕ → ℝ) (v : ℕ → Series) :=
  ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ N k : ℕ, k ≤ 2*N →
    |coeff ℝ k (v N)| ≤ C*((N:ℝ)+1)^D*cap a N k

theorem control_sum (h : Moment a) {v w : ℕ → Series}
    (hv : controlled a v) (hw : controlled a w) :
    controlled a (fun N => v N + w N) := by
  obtain ⟨C,D,hC,vc⟩ := hv
  obtain ⟨B,F,hB,wc⟩ := hw
  refine ⟨C+B,D+F,add_pos hC hB,?_⟩
  intro N k hk
  have ho : 1 ≤ (N:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  rw [map_add,add_mul,add_mul]
  refine (abs_add _ _).trans (add_le_add ((vc N k hk).trans ?_) ((wc N k hk).trans ?_))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right ho (Nat.le_add_right D F)) hC.le) (cap_pos h _ _).le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right ho (Nat.le_add_left F D)) hB.le) (cap_pos h _ _).le

theorem control_mul (h : Moment a) {v w : ℕ → Series}
    (hv : controlled a v) (hw : controlled a w) :
    controlled a (fun N => v N * w N) := by
  obtain ⟨C,D,hC,vc⟩ := hv
  obtain ⟨B,F,hB,wc⟩ := hw
  refine ⟨2*C*B,D+F+1,by positivity,?_⟩
  intro N k hk
  let W := C*((N:ℝ)+1)^D*(B*((N:ℝ)+1)^F)*cap a N k
  have hp : 0 < W := mul_pos (by positivity) (cap_pos h N k)
  rw [coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ W ?_).trans ?_)
  · rintro ⟨x,y⟩ hm
    rw [mem_antidiagonal] at hm
    change x+y=k at hm
    rw [abs_mul]
    have wc' := wc N y (by omega)
    refine (mul_le_mul (vc N x (by omega)) wc' (abs_nonneg _) ((abs_nonneg _).trans (vc N x (by omega)))).trans ?_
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

def jetBound (a : ℕ → ℝ) (f : I → Series) :=
  ∀ i, ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ k : ℕ,
    |coeff ℝ k (f i)| ≤ C*((k:ℝ)+1)^D*a k

theorem remainder (h : Moment a) {f : I → Series} (hf : jetBound a f)
    (p : Relation I) (hb : bounded p) :
    controlled a (fun N => ev (fun i => cut (f i) N) p) := by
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
    · rw [abs_zero]
      exact (mul_pos (by positivity) (cap_pos h N k)).le
  | add p q ih jh =>
    exact control_sum h (ih hb.1) (jh hb.2)
  | mul p q ih jh =>
    exact control_mul h (ih hb.1) (jh hb.2)

variable [Fintype I] [DecidableEq I]

/-- At the first nonzero gradient order, a polynomial lower bound on the
    linearized expression contradicts cubic growth of the log moments. -/
theorem obstruction (h : Moment a) {f : I → Series} (hf : jetBound a f)
    {c : ℝ} (hc : 0 < c) (M : ℕ)
    (fast : ∀ m ≥ M, c * (m:ℝ)^3 ≤ Real.log (a (2*m)))
    (p : Relation I) (hb : bounded p) (d : ℕ)
    (lo : ∀ i, ∀ m < d, coeff ℝ m (grad f p i) = 0)
    {δ : ℝ} (hδ : 0 < δ) (L : ℕ)
    (hi : ∀ n ≥ L, δ*a n ≤ |∑ i, coeff ℝ d (grad f p i)*coeff ℝ n (f i)|) :
    ev f p ≠ 0 := by
  intro rel
  obtain ⟨C,D,hC,rest⟩ := remainder h hf p hb
  apply too_fast a h.pos hc (div_pos (mul_pos hC (h.pos (d+1))) hδ)
    D M (d+1+L) fast
  intro N hN
  have key := first_pole_equation p f (fun i => tail (f i) (N+1)) (N+1) d
    (by omega) rel lo
  simp only [tail,coeff_mk,add_zero] at key
  have kp := congrArg abs (eq_neg_of_add_eq_zero_left key)
  rw [abs_neg] at kp
  have b := hi (N+1) (by omega)
  rw [← kp] at b
  have r := b.trans (rest N (d+(N+1)) (by omega))
  rw [cap,min_eq_left (by omega),show d+(N+1)-N=d+1 by omega] at r
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff hδ]
  linarith only [r]

/-- A nonzero polynomial with distinct exponents is bounded away
    from zero on all sufficiently large positive integers. -/
theorem polynomial_lower (r : I → ℕ) (dist : Function.Injective r)
    (g : I → ℝ) (nz : ∃ i, g i ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ n : ℕ, L ≤ n →
      δ ≤ |∑ i, g i * (n:ℝ)^(r i)| := by
  let good := univ.filter (fun i => g i ≠ 0)
  have ne : good.Nonempty := by
    obtain ⟨i,hi⟩ := nz
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,top⟩ := exists_max_image good r ne
  have gj : 0 < |g j| := abs_pos.mpr (mem_filter.mp hj).2
  let δ := |g j|/2
  have dp : 0 < δ := half_pos gj
  let B := ∑ i ∈ univ.erase j, |g i|
  obtain ⟨L,hL⟩ := exists_nat_gt (B/δ)
  refine ⟨δ,dp,L+1,?_⟩
  intro n hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have np : (0:ℝ) < n := by linarith only [n1]
  have bd : B ≤ (n:ℝ)*δ := (div_le_iff dp).mp
    (hL.le.trans (by exact_mod_cast (show L ≤ n by omega)))
  let term := fun i => g i * (n:ℝ)^(r i)
  let other := ∑ i ∈ univ.erase j, term i
  have small : (n:ℝ)*|other| ≤ B*(n:ℝ)^(r j) := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs term (univ.erase j)) np.le).trans ?_
    dsimp only [B]
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro i hi
    dsimp only [term]
    by_cases hz : g i = 0
    · simp [hz]
    have less : r i + 1 ≤ r j :=
      lt_of_le_of_ne (top i (mem_filter.mpr ⟨mem_univ _,hz⟩))
        (fun e => (mem_erase.mp hi).1 (dist e))
    rw [abs_mul,abs_of_pos (pow_pos np _),mul_left_comm,mul_comm (n:ℝ),← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right n1 less) (abs_nonneg _)
  have small' : |other| ≤ δ*(n:ℝ)^(r j) := by
    apply le_of_mul_le_mul_left _ np
    rw [← mul_assoc]
    exact small.trans (mul_le_mul_of_nonneg_right bd (pow_pos np _).le)
  have rev := abs_sub_abs_le_abs_sub (term j) (∑ i, term i)
  have id : term j - ∑ i, term i = -other := by
    rw [← sum_erase_add univ term (mem_univ j),add_comm,sub_add_cancel_left]
  rw [id,abs_neg] at rev
  have lead : |term j| = 2*δ*(n:ℝ)^(r j) := by
    dsimp only [term,δ]
    rw [abs_mul,abs_of_pos (pow_pos np _)]
    ring
  have basic := le_mul_of_one_le_right dp.le (one_le_pow_of_one_le n1 (r j))
  change δ ≤ |∑ i, term i|
  linarith only [rev,small',lead,basic]

def jets (a : ℕ → ℝ) (r : I → ℕ) (i : I) : Series :=
  PowerSeries.mk (fun n => (n:ℝ)^(r i) * a n)

/-- For the Euler derivatives of a unit-normalized moment sequence with
    superquadratic log growth, no relation can have a nonzero evaluated
    gradient. A relation of minimal total jet degree would have one. -/
theorem euler_obstruction (h : Moment a) (r : I → ℕ) (dist : Function.Injective r)
    {c : ℝ} (hc : 0 < c) (M : ℕ)
    (fast : ∀ m ≥ M, c * (m:ℝ)^3 ≤ Real.log (a (2*m)))
    (p : Relation I) (hb : bounded p)
    (nz : ∃ i, grad (jets a r) p i ≠ 0) : ev (jets a r) p ≠ 0 := by
  classical
  have some_order : ∃ d, ∃ i, coeff ℝ d (grad (jets a r) p i) ≠ 0 := by
    by_contra! zero
    obtain ⟨i,hi⟩ := nz
    apply hi
    ext d
    rw [zero d i,map_zero]
  let d := Nat.find some_order
  have lo : ∀ i, ∀ m < d, coeff ℝ m (grad (jets a r) p i) = 0 := by
    intro i m hm
    by_contra nn
    exact Nat.find_min some_order hm ⟨i,nn⟩
  let g := fun i => coeff ℝ d (grad (jets a r) p i)
  obtain ⟨δ,dp,L,lower⟩ := polynomial_lower r dist g (Nat.find_spec some_order)
  have hf : jetBound a (jets a r) := by
    intro i
    refine ⟨1,r i,one_pos,?_⟩
    intro k
    rw [jets,coeff_mk,abs_of_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _) (h.pos k).le),one_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left (Nat.cast_nonneg k) (le_add_of_nonneg_right one_pos.le) _) (h.pos k).le
  apply obstruction h hf hc M fast p hb d lo dp L
  intro n hn
  simp only [jets,coeff_mk,← mul_assoc,← sum_mul,abs_mul,abs_of_pos (h.pos n)]
  exact mul_le_mul_of_nonneg_right (lower n hn) (h.pos n).le

#print axioms product_bound
#print axioms too_fast
#print axioms remainder
#print axioms obstruction
#print axioms polynomial_lower
#print axioms euler_obstruction
end
end Growth148
