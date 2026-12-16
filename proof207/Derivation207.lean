import Output194
import Mathlib.Tactic.Linarith

namespace Joint207
open Grade194
noncomputable section

variable {E : Type} [Field E] [CharZero E]

structure Flow (E : Type) [Field E] [CharZero E] where
  d : E →ₗ[ℚ] E
  rule : ∀ x y : E, d (x*y) = d x*y+x*d y

namespace Flow
variable (f : Flow E)

theorem d_one : f.d 1 = 0 := by
  have h := f.rule 1 1
  rw [one_mul,mul_one,one_mul] at h
  exact (add_left_cancel (show f.d 1 + f.d 1 = f.d 1 + 0 by rwa [add_zero,eq_comm]))

theorem d_inv {a : E} (ha : a ≠ 0) :
    f.d a⁻¹ = -(a⁻¹*(f.d a*a⁻¹)) := by
  have h := f.rule a a⁻¹
  rw [mul_inv_cancel ha,f.d_one,eq_comm,add_comm,add_eq_zero_iff_eq_neg] at h
  calc
    _ = a⁻¹ * (a * f.d a⁻¹) := by rw [←mul_assoc,inv_mul_cancel ha,one_mul]
    _ = _ := by rw [h,mul_neg]

theorem test_power {y u t : E} {L : Submodule ℚ E} {i : ℕ}
    (h : ∀ j < i, t*(u*y^j*f.d y) ∈ L) :
    t * (u * f.d (y^i)) ∈ L := by
  induction i generalizing u with
  | zero => rw [pow_zero,f.d_one,mul_zero,mul_zero]; exact L.zero_mem
  | succ i ih =>
    rw [pow_succ,f.rule]
    have hh := ih (u := u*y) (fun j hj => by
      rw [mul_assoc u y (y^j),mul_comm y (y^j),←pow_succ]
      exact h _ (by omega))
    convert L.add_mem hh (h i (by omega)) using 1
    ring

/-- The grade of round 194 bounds each exponent, not their sum.
    Test a derivative against all outside multipliers. This keeps the
    undifferentiated factors inside the very same exponent box. -/
theorem test_box {xs : List E} {L : Submodule ℚ E} {w x : E} {n : ℕ}
    (h : ∀ a ∈ (base ℚ xs).atN n, ∀ y ∈ xs, w*(a*f.d y) ∈ L)
    (hx : x ∈ (base ℚ xs).atN n) : w*f.d x ∈ L := by
  induction xs generalizing w x with
  | nil =>
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span ℚ {(1:E)} from hx)
    rw [map_smul,f.d_one,smul_zero,mul_zero]
    exact L.zero_mem
  | cons y xs ih =>
    change x ∈ rows (base ℚ xs) y n (n+1) at hx
    refine Submodule.span_induction (p := fun b => w * f.d b ∈ L) hx ?_ ?_ ?_ ?_
    · rintro b ⟨u,hu,i,hi,rfl⟩
      have old : (w*y^i)*f.d u ∈ L := by
        apply ih _ hu
        intro a ha v hv
        rw [mul_assoc w (y^i),←mul_assoc (y^i),mul_comm (y^i) a]
        exact h (a*y^i) (atom ha hi) v (List.mem_cons_of_mem _ hv)
      have last := f.test_power (u := u) (t := w) (y := y) (L := L) (i := i)
        (fun j hj => h _ (atom hu (lt_trans hj hi)) y (List.mem_cons_self _ _))
      rw [f.rule,mul_add,mul_comm (f.d u),←mul_assoc w]
      exact L.add_mem old last
    · simpa only [map_zero,mul_zero] using L.zero_mem
    · intro a b ha hb
      rw [map_add,mul_add]
      exact L.add_mem ha hb
    · intro c a ha
      rw [map_smul,mul_smul_comm]
      exact L.smul_mem c ha

theorem budget {xs : List E} {B : Grade ℚ E} {k n : ℕ} {x : E}
    (inc : (base ℚ xs).atN n ≤ B.atN n)
    (h : ∀ y ∈ xs, f.d y ∈ B.atN k) (hx : x ∈ (base ℚ xs).atN n) :
    f.d x ∈ B.atN (n+k) := by
  have ht := f.test_box (L := B.atN (n+k)) (w := 1) (fun a ha y hy => by
    rw [one_mul]
    exact B.mul (inc ha) (h y hy)) hx
  simpa only [one_mul] using ht

#print axioms d_inv
#print axioms test_power
#print axioms test_box
#print axioms budget
end Flow
end
end Joint207
