import Lens190
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Positive detour and chord series admit different geometric tails.
The hypotheses state precisely the finite walk bounds still needed. -/
namespace Tail190
open Filter Finset
open scoped BigOperators Topology
noncomputable section

theorem finite (u : ℕ → ℝ) (x : ℝ) (hx : x<1)
    (pos : ∀ n, 0≤u n) (shrink : ∀ n, u (n+1)≤x*u n) (m : ℕ) :
    (∑ i ∈ range m, u i)≤u 0/(1-x) := by
  have z : (∑ i ∈ range m, u i)*(1-x) + u m ≤ u 0 := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      nlinarith only [shrink n,ih]
  rw [le_div_iff (by linarith)]
  linarith [pos m]

theorem summable (u : ℕ → ℝ) (x : ℝ) (hx : x<1)
    (pos : ∀ n, 0≤u n) (shrink : ∀ n, u (n+1)≤x*u n) :
    Summable u ∧ ∑' i, u i ≤ u 0/(1-x) := by
  have h := finite u x hx pos shrink
  have a := summable_of_sum_range_le pos h
  exact ⟨a,tsum_le_of_sum_range_le a h⟩

theorem estimate (p n d : ℕ → ℝ) (x y : ℝ) (hx : x<1) (hy : y<1)
    (a : ∀ i, 0≤p i) (b : ∀ i, 0≤n i)
    (u : ∀ i, p (i+1)≤x*p i) (v : ∀ i, n (i+1)≤y*n i)
    (pair : ∀ i, -n i ≤ d i ∧ d i ≤ p i) :
    Summable (fun i => |d i|) ∧ -n 0/(1-y) ≤ ∑' i, d i ∧ ∑' i, d i ≤ p 0/(1-x) := by
  obtain ⟨sh,h⟩ := summable p x hx a u
  obtain ⟨sk,k⟩ := summable n y hy b v
  have l (i : ℕ) : |d i|≤p i+n i := by
    rw [abs_le]
    constructor <;> linarith [a i,b i,(pair i).1,(pair i).2]
  have sa : Summable (fun i => |d i|) :=
    .of_nonneg_of_le (fun _ => abs_nonneg _) l (sh.add sk)
  have sd : Summable d := summable_abs_iff.mp sa
  have low : (∑' i, -n i) ≤ ∑' i, d i := tsum_le_tsum (fun i => (pair i).1) sk.neg sd
  rw [tsum_neg] at low
  rw [neg_div]
  exact ⟨sa,(neg_le_neg k).trans low,(tsum_le_tsum (fun i => (pair i).2) sd sh).trans h⟩

theorem detour (r m : ℝ) (a : 0≤m) (b : m≤r) :
    (r+3)^2/(r+2)^2 ≤ (m+3)^2/(m+2)^2 := by
  have c : 0≤r:=le_trans a b
  rw [div_le_div_iff (by positivity) (by positivity),←mul_pow,←mul_pow]
  exact pow_le_pow_left (by positivity) (by nlinarith) _

theorem chords (r m : ℝ) (a : 0≤m) (b : m≤r) :
    (4*r+9)/(4*r+5) ≤ (4*m+9)/(4*m+5) := by
  have c : 0≤r:=le_trans a b
  rw [div_le_div_iff (by positivity) (by positivity)]
  nlinarith

theorem plus_factor (r n : ℝ) :
    n*(r+1)*(r+2)+n*(r+2)*(r+3)=2*n*(r+2)^2 := by ring

theorem minus_factor (r : ℝ) : 3*(2*r+2)-(2*r+1)=4*r+5 := by ring

#print axioms finite
#print axioms summable
#print axioms estimate
#print axioms detour
#print axioms chords
#print axioms plus_factor
#print axioms minus_factor
end
end Tail190
