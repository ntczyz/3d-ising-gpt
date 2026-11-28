import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Ring130
open scoped BigOperators
noncomputable section

-- Endpoint-conditioned path weights: pin the first spin, extend the last.
def path (w : ℝ) : Nat → ℝ × ℝ
  | 0 => (1,0)
  | k+1 =>
    let u:=path w k
    (u.1+w*u.2,u.2+w*u.1)
theorem path_sums (w : ℝ) (k : Nat) :
    (path w k).1+(path w k).2=(1+w)^k ∧
    (path w k).1-(path w k).2=(1-w)^k := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    simp only [path,pow_succ]
    constructor
    · linear_combination (1+w)*ih.1
    · linear_combination (1-w)*ih.2

theorem path_pos {w : ℝ} (hw : 0≤w) (k : Nat) : 0<(path w k).1 ∧ 0≤(path w k).2 := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    exact ⟨add_pos_of_pos_of_nonneg ih.1 (mul_nonneg hw ih.2),
        add_nonneg ih.2 (mul_nonneg hw ih.1.le)⟩

def Q (w : ℝ) (k : Nat) := 2*((path w k).1+w*(path w k).2)
noncomputable def C (w : ℝ) (k : Nat) :=
  ((path w k).1-w*(path w k).2)/((path w k).1+w*(path w k).2)
noncomputable def t (w : ℝ) := (1-w)/(1+w)
noncomputable def both (w : ℝ) (k : Nat) := 2*Q (w^2) k / Q w k ^2
noncomputable def next (c : ℝ) := (1+c^2)/2

theorem ringZ (w : ℝ) (k : Nat) : Q w k=(1+w)^(k+1)+(1-w)^(k+1) := by
  unfold Q
  simp only [pow_succ]
  linear_combination (1+w)*(path_sums w k).1 + (1-w)*(path_sums w k).2

theorem sum_pos {w : ℝ} (hw : 0≤w) (k : Nat) : 0<(path w k).1+w*(path w k).2 :=
  add_pos_of_pos_of_nonneg (path_pos hw k).1 (mul_nonneg hw (path_pos hw k).2)

theorem ring_excess {w : ℝ} (hw : 0≤w) (k : Nat) :
    Q w k*(C w k-t w) = 4*w*(1-w)^k/(1+w) := by
  have a := (sum_pos hw k).ne'
  have b : 1+w ≠ 0 := by linarith
  unfold Q C t
  field_simp [a,b]
  rw [←(path_sums w k).2]; ring

theorem local_step {w : ℝ} (hw : 0≤w) (k : Nat) :
    C w k-next (C w k)*t (w^2) = both w k*(C (w^2) k-t (w^2)) := by
  have den := (sum_pos hw k).ne'
  have one : 1+w^2 ≠ 0 := by positivity
  have r : Q (w^2) k*(C (w^2) k-t (w^2))=4*w^2*(1-w^2)^k/(1+w^2) :=
    ring_excess (sq_nonneg w) k
  have d : (path w k).1^2-(path w k).2^2=(1-w^2)^k := by
    rw [show 1-w^2=(1+w)*(1-w) by ring, mul_pow,←(path_sums w k).1,←(path_sums w k).2]; ring
  rw [both,show 2*Q (w^2) k/Q w k^2*(C (w^2) k-t (w^2)) =
      2*(Q (w^2) k*(C (w^2) k-t (w^2)))/Q w k^2 by ring,r,←d]
  unfold Q C next t
  field_simp [den,one]
  ring

-- H is the unbroken-cycle mass; the other retained histories contain a bridge.
noncomputable def mass (w : ℝ) (k : Nat) (n : Nat) :=
  ∏ j ∈ Finset.range n, both (w^(2^j)) k
noncomputable def survive (w : ℝ) (k : Nat) : Nat → ℝ
  | 0 => 1
  | n+1 =>
    let a := w^(2^n)
    mass w k n* next (C a k)+(survive w k n-mass w k n)*next (t a)

theorem bridge_step {w : ℝ} (hw : 0≤w) : next (t w)*t (w^2)=t w := by
  have a : 1+w≠0 := by linarith
  have b : 1+w^2≠0 := by positivity
  unfold t next
  field_simp [a,b]
  ring

theorem survival_formula {w : ℝ} (hw : 0≤w) (k n : Nat) :
    survive w k n*t (w^(2^n)) =
    C w k-mass w k n*(C (w^(2^n)) k-t (w^(2^n))) := by
  induction n with
  | zero => simp [survive,mass]
  | succ n ih =>
    let a := w^(2^n)
    have ha : 0≤a := pow_nonneg hw _
    have hh : mass w k (n+1)=mass w k n*both a k := Finset.prod_range_succ _ _
    have step : w^(2^(n+1)) = a^2 := by rw [pow_succ, pow_mul]
    rw [step,hh,survive]
    change (mass w k n*next (C a k)+(survive w k n-mass w k n)*next (t a))*t (a^2)=_
    change survive w k n*t a = _ at ih
    linear_combination ih - mass w k n * local_step ha k +
      (survive w k n-mass w k n)*bridge_step ha
-- For the marked m-cycle write its denominator also in the usual high-T variable.
theorem thermal_ring {w : ℝ} (hw : 0≤w) (k : Nat) :
    C w k * (1+(t w)^(k+1)) = t w + (t w)^k := by
  have den := (sum_pos hw k).ne'
  have one : 1+w ≠ 0 := by linarith
  have plus := (path_sums w k).1
  have minus := (path_sums w k).2
  unfold C t
  simp only [pow_succ,div_pow]
  field_simp [den,one]
  rw [←plus,←minus]
  ring

theorem all_persist (p r : Nat → ℝ) (B : ℝ) (hB : 0≤B)
    (h0 : ∀ n,0≤p n) (h1 : ∀ n,p n≤1) (small : ∀ n,1-B*r n ≤ p n)
    (halves : ∀ n, 2*r (n+1)≤r n) (n : Nat) :
    1-2*B*(r 0-r n) ≤ ∏ j ∈ Finset.range n, p j := by
  induction n with
  | zero => simp
  | succ n ih =>
    let H := ∏ j ∈ Finset.range n,p j

    have hu : H≤1 := Finset.prod_le_one (fun i _ => h0 i) (fun i _ => h1 i)
    have incr : H*(1-p n)≤1-p n := by
      simpa using mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (h1 n))
    rw [Finset.prod_range_succ]
    change _ ≤ H*p n
    change _ ≤ H at ih
    linarith only [ih,incr,small n,mul_nonneg hB (sub_nonneg.mpr (halves n))]

-- Unconditional q = product of two independent replicas. Pair agreement
-- tests of the three edges of a spanning tree imply all four labels agree.
def mismatch (a b : Bool) : Nat := if a=b then 0 else 1
theorem four_union (a b c d : Bool) :
    (if a=b ∧ b=c ∧ c=d then (0:Nat) else 1) ≤ mismatch a b+mismatch b c+mismatch c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- For four overlap signs, all-equal has Fourier expansion over the eight even subsets.
def z (a : Bool) : Int := if a then -1 else 1
theorem four_even (a b c d : Bool) :
    (if a=b ∧ b=c ∧ c=d then (8:Int) else 0) =
    1+z a*z b+z a*z c+z a*z d+z b*z c+z b*z d+z c*z d+z a*z b*z c*z d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
-- FK at w=1/2 has v=exp(2K)-1=1. A spanning connected
-- edge set on a four-cycle has 3 or 4 edges (five possibilities).
def squareFK (s : Nat) : Nat :=
  let size := ((List.range 4).filter s.testBit).length
  if size ≥ 3 then 2 else 2^(4-size)
theorem fk_count :
    ((List.range 16).map squareFK).sum=82 ∧
    (((List.range 16).filter fun s => ((List.range 4).filter s.testBit).length≥3).map squareFK).sum=10 := by
  native_decide
theorem overlap_not_fk :
    mass (1/2 : ℝ) 3 2 < (10:ℝ)/82 := by
  norm_num [mass,Finset.prod_range_succ,both,ringZ]

-- After the first step isolates the two endpoints with probability at least p,
-- the bridge sector alone gives the following mandatory error.
theorem isolated_tail {u v p : ℝ} (hu : 0<u) (hU : u<1) :
    p*v/t u-p*v = 2*p*v*u/(1-u) := by
  have h1 : 1+u ≠ 0 := by linarith
  have h2 : 1-u ≠ 0 := by linarith
  unfold t
  field_simp [h1,h2]
  ring
def oddRatio (w : ℝ) : Nat → ℝ
  | 0 => 0
  | k+1 => oddRatio w k+(path w k).1
theorem odd_fact (w : ℝ) (k : Nat) : (path w k).2=w*oddRatio w k := by
  induction k with
  | zero => simp [path,oddRatio]
  | succ k ih => simp only [path,oddRatio,ih]; ring
theorem zero_path (k : Nat) : path 0 k=(1,0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [path,ih]
theorem oddRatio_zero (k : Nat) : oddRatio 0 k=k := by
  induction k with
  | zero => simp [oddRatio]
  | succ k ih => simp [oddRatio,ih,zero_path]
def gap (w c : ℝ) := c-next c+w*(1-next c)
theorem tree_gap {w : ℝ} (h : 0≤w) : gap w (t w)=0 := by
  have den : 1+w≠0 := by linarith
  unfold gap next t
  field_simp [den]
  ring
theorem ring_gap {w : ℝ} (h : 0≤w) (k : Nat) :
    gap w (C w k) = 2*w^3*oddRatio w k*(1-w)^k/((path w k).1+w*(path w k).2)^2 := by
  have den := (sum_pos h k).ne'
  unfold gap next C
  field_simp [den]
  rw [←(path_sums w k).2,odd_fact w k]
  ring
theorem extrapolation_exact {w : ℝ} (hw : 0≤w) (k n : Nat) :
    let a := w^(2^n)
    C w k-(survive w k (n+1)-a*(survive w k n-survive w k (n+1))) =
    mass w k n*(2*a^3*oddRatio a k*(1-a)^k/((path a k).1+a*(path a k).2)^2) := by
  dsimp only
  let a:=w^(2^n)
  have h := survival_formula hw k n
  change survive w k n*t a=C w k-mass w k n*(C a k-t a) at h
  have pos : 0≤a := pow_nonneg hw _
  rw [show 2*(w^(2^n))^3*oddRatio (w^(2^n)) k*(1-w^(2^n))^k/
     ((path (w^(2^n)) k).1+w^(2^n)*(path (w^(2^n)) k).2)^2 = gap a (C a k) from (ring_gap pos k).symm]
  rw [survive]
  change C w k-(_-a*(_-_))=_
  have zero := tree_gap pos
  unfold gap at zero ⊢
  change C w k-(mass w k n*next (C a k)+(survive w k n-mass w k n)*next (t a)-
    a*(survive w k n-(mass w k n*next (C a k)+(survive w k n-mass w k n)*next (t a))))=_
  linear_combination -h + (survive w k n-mass w k n)*zero
end
end Ring130
