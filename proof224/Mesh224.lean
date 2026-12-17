import Cube224
import Tangent224
set_option autoImplicit false
namespace Release224
open Finset
theorem decompose (x y e f u w p q r s : ℝ) (a : x<y)
    (j : 3*(y-x)*e≤q-p) (t : q-p≤3*(y-x)*u)
    (h : 3*(y-x)*f≤s-r) (b : y-x≤w) :
    3*(y-x)*(f-e) ≤ (s-q)-(r-p)+3*w*(u-e) := by
  have t' : e≤u := (mul_le_mul_left
    (mul_pos (by norm_num: (0:ℝ)<3) (sub_pos.mpr a))).mp (j.trans t)
  have ok := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr t')
  linarith only [h,t,ok]

theorem sumTel (n : ℕ) (p q : ℕ→ℝ) (h : ∀i<n,p i≤q (i+1)-q i) :
    ∑i∈range n,p i≤q n-q 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih (fun i w=>h i (Nat.lt_succ_of_lt w)),h n (Nat.lt_succ_self _)]

theorem mesh (n : ℕ) (h w : ℝ) (k p q E U f : ℕ→ℝ)
    (r : q n-p n-(q 0-p 0)≤h) (s : E n-E 0≤1) (t : 0≤w)
    (x : ∀i<n,k i<k (i+1)) (b : ∀i<n,k (i+1)-k i≤w)
    (lo : ∀i<n,3*(k (i+1)-k i)*E i≤p (i+1)-p i)
    (hi : ∀i<n,p (i+1)-p i≤3*(k (i+1)-k i)*E (i+1))
    (l : ∀i<n,3*(k (i+1)-k i)*U i≤q (i+1)-q i)
    (g : ∀i<n,2*f i≤243*(U i-E i)) :
    2*(∑i∈range n,(k (i+1)-k i)*f i)≤81*h+243*w := by
  rw [mul_sum]
  let R := fun i=>81*(q i-p i)+243*w*E i
  apply le_trans (sumTel n _ R ?_)
  · dsimp only [R]
    linarith only [r,mul_le_mul_of_nonneg_left s t]
  intro i j
  have o := decompose _ _ _ _ _ _ _ _ _ _ (x i j) (lo i j) (hi i j) (l i j) (b i j)
  dsimp only [R]
  linarith only [o,mul_le_mul_of_nonneg_left (g i j) (sub_nonneg.mpr (x i j).le)]

#print axioms decompose
#print axioms sumTel
#print axioms mesh
end Release224
