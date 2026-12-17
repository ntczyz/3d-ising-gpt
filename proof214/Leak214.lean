import Mass214
import Probe214
namespace Boundary214
noncomputable section

theorem freqInput (M : ℝ → ℝ) (B : ℕ → ℝ) (r m : ℝ) (hi : 0<r) (hu : r<1)
    (h : ∀ x,0<x → x<1 → HasSum (fun n => scale x n*B n) (M x)) (i : ℕ) :
    HasSum (fun n => scale r n*(B n-m)*(r^n)^i) (coeff r i*(M (r^(i+1))-m)) := by
  have a := pow_pos hi (i+1)
  have b : r^(i+1) < 1 := pow_lt_one hi.le hu (by omega)
  have q := ((h _ a b).sub ((unit_mass _ a b).mul_right m)).mul_left (coeff r i)
  rw [one_mul] at q
  apply q.congr_fun
  intro n
  rw [←mul_sub,←mul_assoc,←transfer i r hi hu]
  ring

theorem lowpass (B : ℕ → ℝ) (M : ℝ → ℝ) (r m D c : ℝ) (k : ℕ)
    (hr : 0<r) (hu : r<1) (a : 0≤c) (b : c≤1)
    (h : ∀ x,0<x → x<1 → HasSum (fun n => scale x n*B n) (M x))
    (cap : ∀ i ≤ 2*k, |M (r^(i+1))-m| ≤ D) :
    ∃ P, HasSum (fun n => scale r n*(B n-m)*bump r c n^k) P ∧ |P| ≤ 3^k*D := by
  let f (i : ℕ) := coeff r i*(M (r^(i+1))-m)
  refine ⟨probe c f k 0,?_,?_⟩
  · simpa only [pow_zero,mul_one] using
      probeSum k 0 c r (fun n => scale r n*(B n-m)) f (freqInput M B r m hr hu h)
  · apply freqBound 0 k c f D a b
    intro i _ hi
    have w := coeffBound i r hr hu
    change |coeff r i*(M (r^(i+1))-m)| ≤ D
    rw [abs_mul,abs_of_nonneg w.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) w.2).trans (cap i (by omega))

theorem leak (B : ℕ → ℝ) (m W P e v : ℝ) (k : ℕ) (β g : ℕ → ℝ)
    (w : HasSum β 1) (hW : HasSum (fun n => β n*g n^k) W)
    (hP : HasSum (fun n => β n*(B n-m)*g n^k) P) (N : ℕ)
    (d : ∀ n,|B n-B N| ≤ e ∨ g n≤v) (h : ∀ n,0≤ B n ∧ B n≤3)
    (hp : ∀ n, 0≤β n ∧ 0≤g n) (hl : 0 ≤ e) (u : 0 ≤ v) :
    |(B N-m)*W-P| ≤ e*W+3*v^k := by
  have a := (hW.mul_left (B N-m)).sub hP
  have b := (hW.mul_left e).add (w.mul_left (3*v^k))
  rw [mul_one] at b
  have one (n : ℕ) :
      |(B N-m)*(β n*g n^k)-β n*(B n-m)*g n^k| ≤ e*(β n*g n^k)+3*v^k*β n := by
    obtain ⟨bn,gn⟩ := hp n
    have cg : 0 ≤ β n*g n^k := by positivity
    rw [show (B N-m)*(β n*g n^k)-β n*(B n-m)*g n^k=(B N-B n)*(β n*g n^k) by ring,
      abs_mul,abs_of_nonneg cg,abs_sub_comm]
    rcases d n with low|far
    · exact (mul_le_mul_of_nonneg_right low cg).trans (le_add_of_nonneg_right (by positivity))
    · have t : |B n-B N| ≤ 3 := by rw [abs_le]; constructor <;> linarith [h n,h N]
      apply le_trans (mul_le_mul_of_nonneg_right t cg)
      have z := mul_le_mul_of_nonneg_left (pow_le_pow_left gn far k) bn
      linarith only [z,mul_nonneg hl cg]
  rw [abs_le]
  exact ⟨hasSum_le (fun n => (abs_le.mp (one n)).1) b.neg a,
    hasSum_le (fun n => (abs_le.mp (one n)).2) a b⟩

theorem approximate (x m W A B P e : ℝ) (lo : 0 < W)
    (point : |(x-m)*W-A| ≤ e*W + B) (cap : |A| ≤ P) : |x-m| ≤ e + (B+P)/W := by
  apply le_of_mul_le_mul_right _ lo
  rw [add_mul,div_mul_cancel₀ _ lo.ne',←abs_of_pos lo,←abs_mul,abs_of_pos lo]
  rw [abs_le] at point cap ⊢
  constructor <;> linarith

#print axioms freqInput
#print axioms lowpass
#print axioms leak
#print axioms approximate
end
end Boundary214
