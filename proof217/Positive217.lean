import Atom216
set_option autoImplicit false
namespace Squeeze217
open Finset AllOrders216
noncomputable section

theorem conditionalGap (M U m b ε : ℝ) (h : 0≤U-M ∧ U-M≤b-m) (g : b-m≤ε) :
    U-ε ≤ M ∧ M≤U := by constructor <;> linarith [h.1,h.2]

theorem uniformBox (x A ε b m : ℝ) (a : 1≤A) (r : 0≤x) (u : x≤1)
    (s : minFault x≤b) (v : b≤minFault x+A*x^5) (p : b≤1/2) (w : 0≤b-m)
    (g : b-m≤A*ε^5) (j : minFault x≤m) (t : 0<ε) :
    b-m≤2*A*ε^2*b := by
  have y := sub_nonneg.mp w
  have h := positiveRelative m b x A (A*ε^5) ε r u s v p
    (by rw [abs_sub_comm,abs_of_nonneg w];exact g) t (le_refl _) (by linarith)
  have k := h.2.2
  rwa [clipped,max_eq_right j,min_eq_right (y.trans (le_min p v)),abs_sub_comm,
    abs_of_nonneg w] at k

theorem plusProduct (n : ℕ) (p q : ℕ→ℝ) (x A ε : ℝ) (r : 0≤x)
    (u : x≤1) (a : 1≤A) (e : 0<ε)
    (s : ∀ i<n, minFault x≤q i ∧ q i≤p i ∧ p i≤1/2 ∧
      p i≤minFault x+A*x^5 ∧ p i-q i≤A*ε^5) :
    |(∏i∈range n,(1-q i))-(∏i∈range n,(1-p i))|≤2*A*ε^2 := by
  have p0 (i : ℕ) (hi : i∈range n) : 0≤1-p i :=
    by linarith [(s i (mem_range.mp hi)).2.2.1]
  have w : 0≤2*A*ε^2 := by positivity
  apply le_trans _ (mul_le_of_le_one_right w (show 1-(∏i∈range n,(1-p i))≤1
    from sub_le_self _ (prod_nonneg p0)))
  apply perPin _ _ _ _ w
  intro i hi
  obtain ⟨j,k,l,h,g⟩ := s i hi
  have y := (minFault_bound x r u).1.trans j
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [sub_sub_sub_cancel_left,sub_sub_cancel,abs_of_nonneg (sub_nonneg.mpr k)]
  exact uniformBox _ _ _ _ _ a r u (j.trans k) h l (sub_nonneg.mpr k) g j e

#print axioms conditionalGap
#print axioms uniformBox
#print axioms plusProduct
end
end Squeeze217
