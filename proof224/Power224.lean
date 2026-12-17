import Quad223
set_option autoImplicit false
namespace Release224
theorem power (D d : ℝ) (e : D≤1) (b : 0≤d)
    (h : ∀n:ℕ,0<n→D≤6/n+((n:ℝ)^2-1)*d/2) : 2*D^3≤243*d := by
  by_cases v : D≤0
  · linarith only [b,mul_nonpos_of_nonpos_of_nonneg v (sq_nonneg D)]
  have i := lt_of_not_ge v
  let n := ⌊9/D+1/2⌋₊
  let r : ℝ := n
  have x : r≤9/D+1/2 := Nat.floor_le (by positivity)
  have y : 9/D+1/2<r+1 := Nat.lt_floor_add_one _
  have j := mul_le_mul_of_nonneg_right x i.le
  have k := mul_lt_mul_of_pos_right y i
  rw [add_mul,div_mul_cancel₀ _ i.ne'] at j k
  have t : 8≤r*D := by linarith
  have r8 : 8≤r := by
    have a : 0≤r := Nat.cast_nonneg n
    exact t.trans (mul_le_of_le_one_right a e)
  have p : 0<r := by linarith
  have z : 0<n := Nat.cast_pos.mp p
  have u : D≤6/r+(r^2-1)*d/2 := h n z
  have L := mul_le_mul_of_nonneg_left u p.le
  rw [mul_add,mul_div_cancel₀ _ p.ne'] at L
  have ok : (r*D-9)^2≤D^2/4 := by
    nlinarith only [mul_nonneg (show 0≤D/2-(r*D-9) by linarith)
      (show 0≤D/2+(r*D-9) by linarith)]
  have g : (r*D-9)^2*(r*D+18)≤D^2*(r*D) := by
    have q := mul_le_mul_of_nonneg_right ok (show 0≤r*D+18 by linarith)
    linarith only [q,mul_le_mul_of_nonneg_left (show r*D+18≤4*(r*D) by linarith) (sq_nonneg D)]
  apply (mul_le_mul_left (show 0<r*(r^2-1) by
    have : 0<r^2-1 := by nlinarith
    positivity)).mp
  linarith only [g,L]
#print axioms power
end Release224
