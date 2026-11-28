import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace DomainWall22

-- Number of mismatches between two prefix words among the first n bits.
def mism : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, k, l => mism n k l + if decide (n<k) == decide (n<l) then 0 else 1
theorem prefix_count (n k l : ℕ) (h : k≤l) :
    mism n k l = min n l - min n k := by
  induction n with
  | zero => simp [mism]
  | succ n ih =>
    simp only [mism, ih]
    by_cases a : n<k <;> by_cases b : n<l <;> simp [a,b] <;> omega

def clockDist (H i j : ℕ) := min (max i j-min i j) (2*H-(max i j-min i j))
theorem clock_same (H k l : ℕ) (hk : k<H) (hl : l<H) (h : k≤l) :
    clockDist H k l = mism H k l := by
  rw [prefix_count H k l h]
  unfold clockDist
  omega
theorem clock_complement (H k l : ℕ) (hk : k<H) (hl : l<H) (h : k≤l) :
    clockDist H k (H+l) = H-mism H k l := by
  rw [prefix_count H k l h]
  unfold clockDist
  omega
theorem small_cut (rows cols cost : ℕ) (hr : 0<rows) (hc : 0<cols)
    (h : 2*(rows+cols) ≤ cost) (small : cost≤6) :
    (rows=1 ∧ cols=1) ∨ (rows=1 ∧ cols=2) ∨ (rows=2 ∧ cols=1) := by omega
theorem energy_cases (d b : ℕ) (h : 2*d+b≤6) (hb : 4≤b) (hd : 0<d) :
    d=1 ∧ b=4 := by omega
theorem coeff6 (L H : ℕ) (hh : 2≤H) :
    2*H*(4*L^2+(H-2)*L^2)=2*H*(H+2)*L^2 := by
  obtain ⟨h,rfl⟩ : ∃ h, H=h+2 := ⟨H-2,by omega⟩
  simp
  ring
theorem interface_product (A H u : ℝ) :
    (1+H*A*u^6)*(1+2*A*u^4+2*A*u^6) -
    (1+2*A*u^4+(H+2)*A*u^6) =
    2*H*A^2*u^10*(1+u^2) := by ring
end DomainWall22
