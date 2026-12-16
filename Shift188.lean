import Quot188
/-! A bounded two-step inverse witness at each end advances the annihilator by four.
No diagonalisation is needed. R can be ℤ[[t]], ℚ[[t]] or a field. -/
namespace Shift188
open Transfer188
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (T : V →ₗ[R] V) (B : V →ₗ[R] V →ₗ[R] R)

theorem move (v : V) (n : ℕ) : wave T (T v) n = T (wave T v n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wave, ih, wave]

theorem scale (a : R) (v : V) (n : ℕ) :
    wave T (a • v) n = a • wave T v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wave, ih, map_smul, wave]

theorem both (t : R) (b v : V)
    (sym : ∀ x y, B (T x) y = B x (T y))
    (inv : T (T v) = (t^4) • b) (n : ℕ) :
    t^8 * B b (wave T b n) = B v (wave T v (n+4)) := by
  have h : wave T (T (T v)) n = T (T (wave T v n)) := by
    rw [move,move]
  rw [inv,scale] at h
  change _ = B v (T (T (T (T (wave T v n)))))
  rw [← sym, ← sym, ← h, inv, map_smul,map_smul,LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
  ring

theorem orthogonal (t : R) (b v p : V)
    (sym : ∀ x y, B (T x) y = B x (T y))
    (hp : T p = p) (inv : T (T v) = t^4 • b) (hc : B b p=0) :
    B v p=0 := by
  have h : B (T (T v)) p = B v p := by rw [sym,hp,sym,hp]
  rw [← h,inv,map_smul,LinearMap.smul_apply,hc,smul_zero]

theorem shifted [IsDomain R] (t : R) (ht : t ≠ 0) (b v p : V)
    (Q : V →ₗ[R] V) (s : V →ₗ[R] R)
    (sym : ∀ x y, B (T x) y = B x (T y))
    (inv : T (T v) = (t^4) • b)
    (hp : T p=p) (hc : B b p=0)
    (hQ : ∀ a, T a = (t*t) • Q a + s a • p) (n : ℕ) :
    B b (wave T b n) = t^(2*n) * B v (wave Q v (n+4)) := by
  obtain ⟨c,hh⟩ := Quot188.lift_orbit t T Q s p hp hQ v 0 (n+4)
  rw [zero_smul, add_zero] at hh
  apply mul_left_cancel₀ (pow_ne_zero 8 ht)
  rw [both T B t b v sym inv, hh, map_add,map_smul,map_smul,
      orthogonal T B t b v p sym hp inv hc,smul_zero,add_zero,smul_eq_mul,
      show 2*(n+4)=8+2*n by omega, pow_add, mul_assoc]

theorem shift_dif {A : Type*} [AddCommGroup A] (f : ℕ → A) (s k n : ℕ) :
    dif (fun i => f (i+s)) k n = dif f k (n+s) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [dif,ih,ih,dif,show n+1+s=n+s+1 by omega]

theorem recurrence {A : Type*} [AddCommGroup A] (t : R) (Q P X Y : V →ₗ[R] V)
    (u : V) (r n : ℕ) (h : Split t Q P X Y) (l : V →+ A)
    (cut : ∀ z, l (t^(2*r+1) • z) = 0) (valid : r ≤ n+3) :
    dif (fun j => l (wave Q u (j+4))) (2*r+1) n = 0 := by
  have h1 := annihilate t Q P X Y h u r (n+3-r) l cut
  rw [show n+3-r+r+1=n+4 by omega] at h1
  exact (shift_dif (fun i => l (wave Q u i)) 4 (2*r+1) n).trans h1

#print axioms both
#print axioms orthogonal
#print axioms shifted
#print axioms recurrence
end Shift188
