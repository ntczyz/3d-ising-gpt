import Growth148
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace ThermoTail148
open Filter Finset
open scoped BigOperators
noncomputable section

-- Counts in the exterior and in the smaller, growing interior. The
-- interior sum uses ℓ=m−3, so the three initial empty slices disappear.
def outer (m : ℕ) : ℝ := ∑ i ∈ range m, 2*((i:ℝ)+2)^2
def inner (l : ℕ) : ℝ := ∑ i ∈ range l, 2*((i:ℝ)+1)^2
def missing (l : ℕ) : ℝ := 2*(l:ℝ)^2 + ∑ i ∈ range l, (6*((i:ℝ)+1)-2)

theorem outer_count (m : ℕ) :
    outer m = ((m:ℝ)+1)*(m+2)*(2*m+3)/3-2 := by
  unfold outer
  induction m with
  | zero => norm_num
  | succ m h => rw [sum_range_succ,h,Nat.cast_succ]; ring

theorem inner_count (l : ℕ) :
    inner l = (l:ℝ)*(l+1)*(2*l+1)/3 := by
  unfold inner
  induction l with
  | zero => norm_num
  | succ l h => rw [sum_range_succ,h,Nat.cast_succ]; ring

theorem missing_count (l : ℕ) : missing l = 5*(l:ℝ)^2 + l := by
  unfold missing
  induction l with
  | zero => norm_num
  | succ l h =>
    rw [sum_range_succ,Nat.cast_succ]
    linear_combination h

-- All quantities in the next two lemmas are logarithms except for the
-- point/edge counts. No spectral factor α is lost when conjugating.
theorem upper_assembly (logα logt area p logB : ℝ)
    (h : logα ≤ area*(p-logB)) :
    2*logα-area*logt ≤ area*(2*p-2*logB-logt) := by linarith

theorem lower_assembly (p logB logt log2 k d V N Z mass amp : ℝ)
    (area : 0 ≤ N) (pos : 0 ≤ logB)
    (vol : p*V-k*d ≤ Z)
    (pad : mass = Z-(V-N)*logB)
    (tr : -3*N*log2-V*logt+2*mass ≤ amp) :
    V*(2*p-2*logB-logt)-2*k*d-3*N*log2 ≤ amp := by
  linarith only [tr,pad,vol,mul_nonneg area pos]

theorem cubic_bounds (s C : ℝ) (h : 0 ≤ s) (m : ℕ) (hm : 3≤m)
    (M : ℝ) (l : 2*s*inner (m-3)-C*(m:ℝ)^2 ≤ M)
    (r : M ≤ 2*s*outer m+C*(m:ℝ)^2) :
    (4*s/3)*(m:ℝ)^3-(C+10*s)*(m:ℝ)^2 ≤ M ∧
    M ≤ (4*s/3)*(m:ℝ)^3+(C+10*s)*(m:ℝ)^2 := by
  rw [inner_count,Nat.cast_sub hm] at l
  rw [outer_count] at r
  have hm' : (3:ℝ)≤m := by exact_mod_cast hm
  norm_num only [Nat.cast_ofNat] at l
  constructor
  · refine le_trans ?_ l
    have b : 0 ≤ 74*(m:ℝ)/3-20 := by linarith
    linarith only [mul_nonneg h b]
  · refine le_trans r ?_
    have b : 0 ≤ 4*(m:ℝ)^2-26*(m:ℝ)/3 := by nlinarith
    linarith only [mul_nonneg h b]

theorem exact_rate (s C : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (lo : ∀ m ≥ 3, 2*s*inner (m-3)-C*(m:ℝ)^2 ≤ L m)
    (hi : ∀ m ≥ 3, L m ≤ 2*s*outer m+C*(m:ℝ)^2) :
    Tendsto (fun m : ℕ => L m/(m:ℝ)^3) atTop (nhds (4*s/3)) := by
  let b := 4*s/3
  let D := C+10*s
  have left : Tendsto (fun m : ℕ => b-D/m) atTop (nhds b) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=b)).sub
       (tendsto_const_div_atTop_nhds_zero_nat D)
  have right : Tendsto (fun m : ℕ => b+D/m) atTop (nhds b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=b)).add
       (tendsto_const_div_atTop_nhds_zero_nat D)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
  · filter_upwards [eventually_ge_atTop 3] with m hm
    have pos : 0<(m:ℝ) := Nat.cast_pos.mpr (by omega)
    apply (le_div_iff (pow_pos pos 3)).mpr
    rw [show (b-D/m)*(m:ℝ)^3 = b*(m:ℝ)^3-D*(m:ℝ)^2 by field_simp; ring]
    exact (cubic_bounds s C hs m hm (L m) (lo _ hm) (hi _ hm)).1
  · filter_upwards [eventually_ge_atTop 3] with m hm
    have pos : 0<(m:ℝ) := Nat.cast_pos.mpr (by omega)
    apply (div_le_iff (pow_pos pos 3)).mpr
    rw [show (b+D/m)*(m:ℝ)^3 = b*(m:ℝ)^3+D*(m:ℝ)^2 by field_simp; ring]
    exact (cubic_bounds s C hs m hm (L m) (lo _ hm) (hi _ hm)).2

-- Tilted tail. Using q=r², both Chernoff bounds have gain of order r⁴.
theorem tilt_delta (a r : ℝ) :
    a*(r^2+r)^3-a*r^6-r*(3*a*r^4) = 3*a*r^4+a*r^3 ∧
    a*(r^2-r)^3-a*r^6+r*(3*a*r^4) = 3*a*r^4-a*r^3 := by
  constructor <;> ring

theorem tail_constant (a q : ℝ) :
    a*q^3-q*(3*a*q^2) = -2*a*q^3 ∧
    27*a*(-2*a*q^3)^2 = 4*(3*a*q^2)^3 := by constructor <;> ring

-- Use the tilted probability moments a_n=b_(n+1)/b_1.
def normalized (b : ℕ → ℝ) (n : ℕ) := b (n+1) / b 1

theorem tilted_moment (b : ℕ → ℝ) (hp : ∀ n, 0 < b n) (hm : Monotone b)
    (hc : ∀ n, b (n+1)^2 ≤ b n * b (n+2)) :
    Growth148.Moment (normalized b) := by
  refine ⟨div_self (hp 1).ne',fun i => div_pos (hp _) (hp 1),?_,?_⟩
  · intro i j h
    exact div_le_div_of_nonneg_right (hm (Nat.add_le_add_right h 1)) (hp 1).le
  · intro i
    unfold normalized
    rw [div_pow,div_mul_div_comm,← sq]
    exact div_le_div_of_nonneg_right (hc (i+1)) (sq_nonneg _)

theorem tilted_lower (b : ℕ → ℝ) (hp : ∀ n, 0 < b n) (hm : Monotone b)
    (s C : ℝ) (hs : 0 < s)
    (lo : ∀ m ≥ 3, 2*s*inner (m-3)-C*(m:ℝ)^2 ≤ Real.log (b (2*m))) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (s/3)*(m:ℝ)^3 ≤ Real.log (normalized b (2*m)) := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((C+10*s+|Real.log (b 1)|)/s)
  refine ⟨max 3 L, ?_⟩
  intro m hm'
  have m3 : 3≤m := by omega
  have atleast : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have mult : C+10*s+|Real.log (b 1)| ≤ (m:ℝ)*s :=
    (div_le_iff hs).mp (hL.le.trans (by exact_mod_cast (show L≤m by omega)))
  have bl := lo m m3
  rw [inner_count,Nat.cast_sub m3] at bl
  norm_num only [Nat.cast_ofNat] at bl
  have err := mul_le_mul_of_nonneg_right mult (sq_nonneg (m:ℝ))
  have minSq : 1 ≤ (m:ℝ)^2 := by nlinarith
  have err' : Real.log (b 1) ≤ |Real.log (b 1)| * (m:ℝ)^2 :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) minSq)
  have corr : 0 ≤ 74*(m:ℝ)/3-20 := by linarith
  have mono := Real.log_le_log (hp (2*m)) (hm (Nat.le_succ (2*m)))
  rw [normalized,Real.log_div (hp _).ne' (hp _).ne']
  linarith only [bl,err,err',mul_nonneg hs.le corr,mono]

theorem excludes {I : Type*} [Fintype I] [DecidableEq I]
    (b : ℕ → ℝ) (hp : ∀ n, 0 < b n) (hm : Monotone b)
    (hc : ∀ n, b (n+1)^2 ≤ b n * b (n+2))
    (s C : ℝ) (hs : 0 < s)
    (lo : ∀ m ≥ 3, 2*s*inner (m-3)-C*(m:ℝ)^2 ≤ Real.log (b (2*m)))
    (r : I → ℕ) (distinct : Function.Injective r) (p : Growth148.Relation I)
    (hb : Growth148.bounded p)
    (nz : ∃ i, MovingPole148.grad (Growth148.jets (normalized b) r) p i ≠ 0) :
    MovingPole148.ev (Growth148.jets (normalized b) r) p ≠ 0 := by
  obtain ⟨M,fast⟩ := tilted_lower b hp hm s C hs lo
  exact Growth148.euler_obstruction (tilted_moment b hp hm hc) r distinct
    (div_pos hs (by norm_num : (0:ℝ)<3)) M fast p hb nz

#print axioms inner_count
#print axioms outer_count
#print axioms missing_count
#print axioms lower_assembly
#print axioms upper_assembly
#print axioms exact_rate
#print axioms tilt_delta
#print axioms tail_constant
#print axioms tilted_moment
#print axioms tilted_lower
#print axioms excludes
end
end ThermoTail148
