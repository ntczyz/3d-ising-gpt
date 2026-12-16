import Mathlib.Tactic.Abel
import Transfer188

/-! Exact centered transfer on the quotient by a Perron eigenline.
The scalar ring can be the formal power series ring; no division by t. -/
namespace Quot188
open Transfer188
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Subtract one linear coordinate times the normalized Perron vector. -/
def remove (D : V →ₗ[R] V) (s : V →ₗ[R] R) (w : V) : V →ₗ[R] V where
  toFun v := D v - s v • w
  map_add' a b := by
    simp only [map_add,add_smul]
    abel
  map_smul' a b := by
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul,smul_sub]

theorem deflate (t : R) (T U : V →ₗ[R] V) (s : V →ₗ[R] R) (e p w : V)
    (hT : ∀ v, T v = s v • e + (t*t) • U v)
    (hp : p = e + (t*t) • w) (v : V) :
    T v = (t*t) • remove U s w v + s v • p := by
  change T v = (t*t) • (U v - s v • w) + s v • p
  rw [hT,hp,smul_add,smul_sub,smul_comm (t*t) (s v)]
  abel

/-- For U = the nonempty rows of the normalized transfer divided by t²,
P keeps the masks of size 2. The other nonempty rows of U have at least
two extra powers. The assumptions are just these four row factorizations. -/
theorem split_of_rows (t : R) (U P X Y : V →ₗ[R] V)
    (s : V →ₗ[R] R) (w x y : V)
    (low : ∀ v, U v = P v + t • X v)
    (high : ∀ v, U v - P (U v) = (t*t) • Y v)
    (lead : w = t • x) (upper : w - P w = (t*t) • y) :
    Split t (remove U s w) P (remove X s x) (remove Y s y) := by
  constructor
  · intro v
    change U v - s v • w = P v + t • (X v - s v • x)
    rw [low, lead, smul_sub, smul_comm t (s v), add_sub_assoc]
  · intro v
    change U v - s v • w - P (U v - s v • w) = (t*t) • (Y v - s v • y)
    rw [map_sub, map_smul, smul_sub, smul_comm (t*t) (s v), ← high, ← upper, smul_sub]
    abel

theorem lift_orbit (t : R) (T Q : V →ₗ[R] V) (s : V →ₗ[R] R) (p : V)
    (hp : T p = p) (h : ∀ v, T v = (t*t) • Q v + s v • p)
    (v : V) (c : R) (n : ℕ) :
    ∃ b : R, wave T (v + c • p) n = t^(2*n) • wave Q v n + b • p := by
  induction n with
  | zero =>
    refine ⟨c,?_⟩
    simp [wave]
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨t^(2*n)*s (wave Q v n)+b, ?_⟩
    rw [wave, hb,map_add,map_smul,map_smul,hp,h (wave Q v n),smul_add,
        ← mul_smul,← mul_smul, Nat.mul_succ, pow_add, pow_two, add_smul, wave,add_assoc]

/-- L is the left eigenfunctional with L p = 1 and C the observable.
The subtracted initial vector can use any scalar c, e.g. its empty coefficient. -/
theorem covariance (t : R) (T Q : V →ₗ[R] V) (s L : V →ₗ[R] R)
    (p : V) (C : V →ₗ[R] V) (hp : T p = p)
    (ht : ∀ v, T v = (t*t) • Q v + s v • p)
    (hl : L p = 1) (fix : ∀ v, L (T v) = L v) (c : R) (n : ℕ) :
    L (C (wave T (C p) n)) - (L (C p))^2 =
      t^(2*n) * (L (C (wave Q (C p - c • p) n)) - L (C p) * L (wave Q (C p - c • p) n)) := by
  have f (k : ℕ) : L (wave T (C p) k) = L (C p) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [wave,fix,ih]
  obtain ⟨b,hb⟩ := lift_orbit t T Q s p hp ht (C p - c • p) c n
  rw [sub_add_cancel] at hb
  have m := f n
  rw [hb,map_add,map_smul,map_smul,hl,smul_eq_mul,smul_eq_mul,mul_one] at m
  have bval := eq_sub_of_add_eq' m
  rw [hb,map_add,map_smul,map_smul,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,bval]
  ring

#print axioms deflate
#print axioms split_of_rows
#print axioms lift_orbit
#print axioms covariance

end Quot188
