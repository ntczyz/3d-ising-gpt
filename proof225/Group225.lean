import Scale225
import Tail225
import Sample225
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false
namespace Certificate225
open Boundary214 Pinned215 Finset
noncomputable section

def grouped (w : ℕ→ℝ) (i : ℕ) :=
  corrected (radial i^(2^i:ℕ)) (window w (2^i) (radial i))

def variation (w : ℕ→ℝ) (k i : ℕ) :=
  |grouped w (k+(i+1))-grouped w (k+i)|

theorem allCorrections (w : ℕ→ℝ) (S : ℝ→ℝ) (s m M : ℝ)
    (z : realises w S) (k : ℕ) (a : 2≤k)
    (v : ∀ r, 0 < r → r < 1 → s ≤ S r ∧ S r ≤ 1)
    (d : ∀ r t, 0 < r → r ≤ t → t < 1 → S t ≤ S r)
    (h : S (radial k)-s≤M-m) :
    Summable (variation w k) ∧ (∑' i,variation w k i)≤M-m+6*(1/2:ℝ)^k := by
  let l := fun i=>S (radial (k+i))
  let p := fun i=>grouped w (k+i)
  let e := fun i=>2*(1/2:ℝ)^(k+i)
  have j (i : ℕ) : 2≤k+i := a.trans (Nat.le_add_right _ _)
  have u (i : ℕ) : l (i+1)≤l i := by
    have b := (stableEnd _ (j (i+1))).2
    exact d _ _ (stableEnd _ (j i)).1 (priceStep _ (j i)) b
  have t (i : ℕ) : |p i-l i|≤e i := by
    obtain ⟨x,y⟩ := stableEnd _ (j i)
    have r := sharp w S z _ x y (2^(k+i))
    exact (centered _ _ _ (pow_nonneg x.le _) (v _ x y).2 r).trans
      (radiusBound _ _ (pow_nonneg x.le _) (shrink _ (j i)))
  have g (i : ℕ) : 2*e (i+1)≤e i := by
    dsimp only [e]
    rw [←Nat.add_assoc,pow_succ]
    linarith
  have r (i : ℕ) : s≤l i :=
    (v _ (stableEnd _ (j i)).1 (stableEnd _ (j i)).2).1
  have each (n : ℕ) : ∑i∈range n,variation w k i≤M-m+6*(1/2:ℝ)^k := by
    apply le_trans (var_tail s p l e t g u r n)
    dsimp only [l,e,Nat.add_zero]
    linarith only [h]
  have ok := summable_of_sum_range_le (f:=variation w k) (fun i=>abs_nonneg _) each
  exact ⟨ok,le_of_tendsto' ok.hasSum.tendsto_sum_nat each⟩

#print axioms allCorrections
end
end Certificate225
